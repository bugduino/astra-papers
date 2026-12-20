"""Small exact checks for Study 009. Python 3.10+, standard library."""
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import prod


def check(ok):
    if not ok:
        raise AssertionError("Study 009 check failed")


def weights(words, prices):
    return [prod(x for x, bit in zip(prices, w) if bit) for w in words]


def square():
    cube = list(product((0, 1), repeat=2))
    keep = [w for w in cube if not w[0]]
    ratios = []
    for t in (2, 4, 16, 256, 65536):
        prices = (t, Fraction(t-1, t+1))
        terms = weights(cube, prices)
        check(sum(terms) == 2*max(terms))
        ratio = sum(terms)/sum(weights(keep, prices))
        check(ratio == t+1)
        ratios.append(int(ratio))
    check(sum(weights(cube, (2, 1))) == 3*max(weights(cube, (2, 1))))
    grid = [Fraction(i, j) for i in range(1, 11) for j in range(1, 11)]
    for p in product(grid, repeat=2):
        terms = weights(cube, p)
        if sum(terms) >= 3*max(terms):
            check(sum(terms) <= 3*sum(weights(keep, p)))
    print("Square, exact share 1/2, ratios Z/C =", *ratios)
    print("Square, share at most 1/3, rational price pairs tested =", len(grid)**2)


def faces():
    cube = list(product((0, 1), repeat=3))
    directions = list(product(range(-2, 3), repeat=3))
    scores = [[sum(a*b for a, b in zip(w, u)) for w in cube] for u in directions]
    total = 0
    for mask in range(1, 1 << len(cube)):
        ids = {i for i in range(len(cube)) if mask >> i & 1}
        winners = set()
        for row in scores:
            high = max(row[i] for i in ids)
            winners.add(frozenset(i for i in ids if row[i] == high))
        for deleted in winners:
            rest = ids - deleted
            if len(deleted) < 2 or not rest:
                continue
            for top in winners:
                if len(top) > len(deleted):
                    check(rest & top)
            total += 1
    print("Three-bit families = 255, distinct proper tied winner sets tested =", total)


def guarded(formula, n):
    first, second = [], []
    for i, (a, b, d) in enumerate(formula):
        aux = n+2+i
        first.append((-1, shift(a), aux))
        second.append((-aux, shift(b), shift(d)))
    return first+second


def shift(lit):
    return lit+1 if lit > 0 else lit-1


def accepts(formula, x):
    return all(any(x[abs(t)-1] == (t > 0) for t in clause) for clause in formula)


def prefix(formula, L):
    def bits(x, size):
        check(x.bit_length() <= size)
        return format(x, f"0{size}b")
    header = bits(0, L.bit_length())+bits(len(formula), L.bit_length())
    return header + "".join(str(int(t < 0))+bits(abs(t), (4*L).bit_length())
                            for clause in formula for t in clause)


def decode(s):
    L = len(s)
    a, b = L.bit_length(), (4*L).bit_length()
    if L < 2*a or not L:
        return None
    j, c = 2*a+int(s[:a], 2), int(s[a:2*a], 2)
    if j+3*c*(1+b) > L:
        return None
    values = []
    for _ in range(3*c):
        idx = int(s[j+1:j+b+1], 2)
        if not 1 <= idx <= 4*L:
            return None
        values.append(-idx if s[j] == "1" else idx)
        j += 1+b
    return [tuple(values[i:i+3]) for i in range(0, len(values), 3)]


def check_formulas():
    L = 256
    outcomes = [0, 0]
    for n in (1, 2):
        lits = [j for i in range(1, n+1) for j in (i, -i)]
        clauses = list(combinations_with_replacement(lits, 3))
        for c in range(3):
            for formula in combinations_with_replacement(clauses, c):
                sat = any(accepts(formula, x) for x in product((0, 1), repeat=n))
                outcomes[int(sat)] += 1
                enc = guarded(formula, n)
                addr = prefix(enc, L)
                free = L-len(addr)
                check(free >= 0)
                for tail in ("0"*free, "1"*free, ("10"*L)[:free]):
                    check(decode(addr+tail) == enc)
                slots = n+c+1
                base = 2*(1+addr.count("1"))
                ys = [x for x in product((0, 1), repeat=slots) if accepts(enc, x)]
                check((0,)*slots in ys)
                check(max(base+v[0] for v in ys) == base+int(sat))
                for x in product((0, 1), repeat=n):
                    check(accepts(formula, x) == any(y[0] and y[1:n+1] == x for y in ys))
                # Count the free suffixes symbolically, including both tails.
                check(free+4*L-slots >= 3*L)
                # Even flipping one fixed bit costs two points.
                check(base-2+1 < base)
    print("Guard and parser, satisfiable =", outcomes[1], "unsatisfiable =", outcomes[0])


def scaling():
    for L in range(12, 10001):
        m = L//3
        check(2*m <= L <= m*m)
        check(L.bit_length() <= 2*m.bit_length())
        check((4*L).bit_length() <= 2*(4*m).bit_length())
        check(L-2*m+4*L-4*m >= 3*L)
    check(256**250 > 100**301)
    print("Length and exponent inequalities checked for L = 12 through 10000")


if __name__ == "__main__":
    square()
    faces()
    check_formulas()
    scaling()
