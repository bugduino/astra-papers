"""Small independent checks for Study 008. Run with Python 3.10 or later."""
from itertools import combinations, product
from math import prod


def require(condition):
    if not condition:
        raise AssertionError("independent check failed")


def parse(formula, assignment):
    p = len(formula)
    width, index = p.bit_length(), (4 * p).bit_length()
    if len(assignment) != 4 * p or 2 * width > p:
        return False
    start = 2 * width + int(formula[:width] or "0", 2)
    count = int(formula[width:2 * width] or "0", 2)
    if start + count * 3 * (index + 1) > p:
        return False
    for _ in range(count):
        ok = False
        for _ in range(3):
            neg = formula[start] == "1"
            j = int(formula[start + 1:start + index + 1], 2)
            if j < 1 or j > 4 * p:
                return False
            ok |= assignment[j - 1] != neg
            start += index + 1
        if not ok:
            return False
    return True


def flagged(bits):
    p = len(bits) // 5
    require(len(bits) == 5 * p + 1)
    return "1" not in bits or (
        bits[-1] == "1" and parse(bits[:p], tuple(c == "1" for c in bits[p:-1])))


def encode(p, clauses, skip=0):
    width, index = p.bit_length(), (4 * p).bit_length()
    header = f"{skip:0{width}b}{len(clauses):0{width}b}"
    body = "".join(f"{neg}{j:0{index}b}" for clause in clauses for neg, j in clause)
    require(len(header) + skip + len(body) <= p)
    return (header + "1" * skip + body).ljust(p, "1")


def check_sat():
    p = 128
    literals = list(product(range(2), (1, 2)))
    clauses = list(product(literals, repeat=3))
    total = 0
    for f in product(clauses, repeat=2):
        bits = encode(p, f, 3)
        for x in product(range(2), repeat=2):
            expected = all(any(x[j-1] != neg for neg, j in c) for c in f)
            assignment = "".join(map(str, x)).ljust(4 * p, "1")
            require(flagged(bits + assignment + "1") == expected)
            total += 1
    # The first literal is true, the third index is still invalid.
    for j in (0, 4*p+1):
        bad = encode(p, [[(0, 1), (0, 2), (0, j)]])
        require(not flagged(bad + "1" * (4*p+1)))
    require(flagged("0" * (5*p+1)))
    require(not flagged("1" * (5*p) + "0"))
    require(not flagged("1" * (5*p+1)))
    require(not flagged("000001"))
    require(flagged(encode(p, []) + "0" * (4*p) + "1"))
    print(f"Flagged SAT  {total} formula and assignment pairs, 7 boundary cases")


def transform(x, matrices):
    """Apply one small matrix to each coordinate of a dense tuple array."""
    for axis, matrix in enumerate(matrices):
        rows = len(matrix)
        y = {}
        for address, value in x.items():
            for i in range(rows):
                key = address[:axis] + (i,) + address[axis+1:]
                y[key] = y.get(key, 0) + matrix[i][address[axis]] * value
        x = y
    return x


def contract(x, a, b, c, constants, d):
    left = transform(x, [a] * d)
    middle = transform(constants, [c] * d)
    return transform({i: v * middle[i] for i, v in left.items()}, [b] * d)


def transpose(a):
    return list(zip(*a))


def check_five():
    # 0 denotes bottom. Leaves are 1 to 4, addresses use 0 to 3.
    a = [[int(x == 0 or i == x) for x in range(5)] for i in range(5)]
    c = [[-1 if i == 0 else int(i == z + 1) for z in range(4)] for i in range(5)]
    total = 0
    for d in (2, 4, 6):
        bank = {addr: (17 + sum((j + 3)**3 * v for j, v in enumerate(addr))) % 101
                for addr in product(range(4), repeat=d)}
        x, expected = {}, {}
        for label, chosen in enumerate(combinations(range(d), d // 2)):
            src, dst = {}, []
            for symbols in product(range(1, 5), repeat=d//2):
                ins, outs = iter(symbols), iter(symbols)
                u = tuple(next(ins) if i in chosen else 0 for i in range(d))
                v = tuple(0 if i in chosen else next(outs) for i in range(d))
                require(u not in x)
                x[u] = src[u] = (sum(symbols) + 7 * label) % 13 - 6
                dst.append(v)
            for v in dst:
                require(v not in expected)
                expected[v] = sum(value * bank[tuple(i + j - 1 for i, j in zip(u, v))]
                                  for u, value in src.items())
        actual = contract(x, a, transpose(a), c, bank, d)
        require(all(actual[v] == y for v, y in expected.items()))
        total += len(expected)
    print(f"Five-product transform  {total} selected entries in dimensions 2, 4 and 6")


def check_hankel():
    total = 0
    for g, d in ((2, 3), (3, 2), (4, 2)):
        nodes = range(2*g)
        delta = prod(j-i for i, j in combinations(nodes, 2))**2
        a = [[u**x for x in range(g)] for u in nodes]
        # Independent construction of the scaled inverse by interpolation.
        c = []
        for u in nodes:
            row, denom = [1], 1
            for v in nodes:
                if v == u:
                    continue
                row = [left - v*right for left, right in zip([0]+row, row+[0])]
                denom *= u-v
            require(delta % denom == 0)
            c.append([z * (delta // denom) for z in row])

        def index(addr):
            return sum(g**j * z for j, z in enumerate(addr))

        def h(q):
            return (q**3 + 9*q + 51) % 127 - 47

        bank = {v: h(index(v)) for v in product(nodes, repeat=d)}
        x = {v: index(v) % 11 - 3 for v in product(range(g), repeat=d)}
        actual = contract(x, a, transpose(a), c, bank, d)
        for v in x:
            expected = delta**d * sum(z * h(index(u)+index(v)) for u, z in x.items())
            require(expected == actual[v])
            total += 1
    print(f"Integer Hankel transform  {total} outputs including radix carries")


def check_ranks():
    # The 2-planes in F_17^3 are the kernels of normalized nonzero rows.
    p, gamma, b, k, t = 17, 3, 4, 2, 3
    c = lambda n: pow(gamma, -(n*(n-1)//2), p)
    d = lambda n: pow(gamma, n*(n-1)//2, p)
    for i, j in product(range(2*b*k), range(t)):
        require(c(i)*d(i+j)*c(j) % p == pow(gamma, i*j, p))
    count = 0
    for leading in range(t):
        for rest in product(range(p), repeat=t-leading-1):
            normal = (0,)*leading + (1,) + rest
            free = [i for i in range(t) if i != leading]
            rank_sum = 0
            for block in range(b):
                rows = [tuple((pow(gamma, i*j, p) - normal[j]*pow(gamma, i*leading, p)) % p
                              for j in free) for i in range(2*k*block, 2*k*(block+1))]
                rank_sum += int(any(u or v for u, v in rows))
                rank_sum += int(any((u*y-v*x) % p for (u, v), (x, y) in combinations(rows, 2)))
            require(rank_sum >= b*k-t)
            count += 1
    require(count == p*p+p+1)
    print(f"Folded ranks  {count} planes over the field of order {p}")


def check_paired_prices():
    """Exhaust families of up to three bits, including the zero-bit word."""
    families = trials = 0
    for n in range(4):
        words = list(product((0, 1), repeat=n))
        for mask in range(1, 1 << len(words)):
            family = [y for j, y in enumerate(words) if mask >> j & 1]
            families += 1
            terms = [tuple(2*i+bit for i, bit in enumerate(y)) for y in family]
            require(len(set(terms)) == len(family))
            for w in product(range(-2, 3), repeat=n):
                h = max(sum(b*p for b, p in zip(y, w)) for y in family)
                t = 1 + max((0, *w))
                for v in (tuple(max(0, p) for p in w), (t,)*n, (t+1,)*n):
                    prices = [a for p, q in zip(w, v) for a in (q, q-p)]
                    require(all(a >= 0 for a in prices))
                    value = min(sum(prices[j] for j in term) for term in terms)
                    require(value == sum(v) - h)
                    trials += 1
    print(f"Paired prices  {families} nonempty families, {trials} evaluations")


if __name__ == "__main__":
    check_sat()
    check_ranks()
    check_hankel()
    check_five()
    check_paired_prices()
    require(512**51 <= 25**100 and 256**250 > 100**301)
    print("Exponent inequalities  passed")
