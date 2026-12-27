"""Finite examples for Verifying real matrix products on finite grids.
Run under Python 3.10+ without -O. Uses no packages or random samples.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def add(x, y):
    return tuple(a+b for a, b in zip(x, y, strict=True))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def rank(rows):
    a = [list(map(Q, r)) for r in rows]
    k = 0
    for j in range(len(a[0])):
        i = next((i for i in range(k, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[k], a[i] = a[i], a[k]
        row = [x / a[k][j] for x in a[k]]
        for i in range(k+1, len(a)):
            a[i] = [x - a[i][j]*y for x, y in zip(a[i], row)]
        k += 1
        if k == len(a):
            break
    return k


def basis(n):
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


def lifted():
    # q = (input, e, z1, z2). D maps y to (y,y).
    # C = (1,-1), report = R1. The input and both z's enter factors.
    a = [(1, 0, 2, -1), (-1, 0, 3, 0)]
    b = [(2, 0, 0, 1), (0, 0, -1, 2)]
    def evaluate(q):
        u, e, z, w = q
        a1, a2 = (dot(row, q)+i for i, row in enumerate(a))
        b1, b2 = (dot(row, q)-2 for row in b)
        r1, r2 = a1*b1-z+1, a2*b2-u-w
        return (r1-r2-e, e*(2*b1-1-3*b2+a2)+7*(z-3),
                e*(-b1+a1-2*a2+1)+7*(w-1), r1+2*u)
    def term(j, x, y, dual):
        sign = 1-2*j
        first = (dot(a[j], x), dot(b[j], x), sign*x[1])
        second = (dot(a[j], y), dot(b[j], y), sign*y[1])
        third = (dot(a[j][2:], dual[1:3]), dot(b[j][2:], dual[1:3]),
                 sign*dual[0] + (dual[3] if j == 0 else 0))
        v = 0
        for s, t in product((-1, 1), repeat=2):
            monomial = s*t
            for i, k, l in (first, second, third):
                monomial *= i+s*k+t*l
            v += monomial
        return Q(v, 4)
    origin = (0,)*4
    cases = 0
    for x, y, dual in product(basis(4), repeat=3):
        value = dot(evaluate(add(x, y)), dual) - dot(evaluate(x), dual)
        value += dot(evaluate(origin), dual) - dot(evaluate(y), dual)
        assert value == sum(term(j, x, y, dual) for j in (0, 1))
        cases += 1
    print("Joint second differential, all tensor entries:", cases)


def singular():
    # H = lambda*z-u2, reports (z,u1*u3).
    # The curve u=(x,lambda*(x^2+y^2),y) specializes to the correct
    # surface. The implicit graph loses just the first report direction.
    for x, y, lam in product(range(-2, 3), range(-2, 3), (0, 1, Q(1, 9))):
        b = [[1, 0, 0], [0, lam, 0], [0, 0, 1], [0, 1, 0], [y, 0, x]]
        assert rank(b) == 3
        columns = list(zip(*b))
        kill = (-y, 0, -x, 0, 1)
        assert all(dot(kill, v) == 0 for v in columns)
        if lam == 0:
            defect = [(-2*x, 0, -2*y, 1, 0), kill]
            assert rank([[dot(row, v) for v in columns] for row in defect]) == 1
        assert dot(kill, (0, 0, 0, 0, 1)) == 1
    print("Singular plane, one lost and one retained report: 75 cases")


def restore():
    masks = 0
    seen = set()
    for n in range(2, 6):
        for h in range((n*n-1)//6+1):
            for holes in combinations(range(n*n), h):
                cols = [tuple(i for i in range(n) if n*i+j not in holes)
                        for j in range(n)]
                cols.sort(key=len)
                bad = sum(2*len(col) <= n for col in cols)
                assert 3*bad < n
                for j in range(n):
                    nodes = tuple(k*n+i+1 for k in range(3)
                                  for i in cols[(j-k*bad) % n])
                    selected = nodes[:n]
                    assert len(set(selected)) == n
                    if selected not in seen:
                        assert rank([[v**i for v in selected] for i in range(n)]) == n
                        seen.add(selected)
                masks += 1
    print("Coordinate spaces for sides 2 through 5:", masks)
    print("Distinct Vandermonde tests:", len(seen))


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def pairs():
    grid = list(product((0, 1), repeat=4))
    freq = Counter()
    checked = 0
    for y, z in product(grid, repeat=2):
        delta = tuple(a-b for a, b in zip(y, z))
        r = rank([delta[:2], delta[2:]])
        freq[r] += 1
        values = [mul(x, delta) for x in grid]
        for mask in grid:
            # L is spanned by the coordinate directions indicated by 1's.
            fibers = Counter(tuple(a for a, flag in zip(v, mask) if not flag)
                             for v in values)
            assert max(fibers.values()) <= 2**(4+sum(mask)-2*r)
            checked += 1
    for r, count in freq.items():
        assert count*2**((2-r)**2) <= comb(2, r)*len(grid)**2
    print("Right-difference rank frequencies:", sorted(freq.items()))
    print("Pair fibers over coordinate quotients:", checked)
    # A finite set of reports can be separated by one scalar.
    errors = {tuple(a-b for a, b in zip(mul(x,y),z))
              for x, y, z in product(grid, grid, product(range(3), repeat=4))}
    assert all(dot(e, (1, 5, 25, 125)) for e in errors if any(e))
    assert dot((5, -1, 0, 0), (1, 5, 25, 125)) == 0
    print("Finite report errors separated, excluding zero:", len(errors)-1)


def thresholds():
    for n in range(2, 401):
        d = n*n
        m = (d+53)//54
        assert 54*(m-1) < d <= 54*m
        assert 3*d - 4*n >= d
        for b in range(2, 65):
            assert 108*m*(b-1) >= d*b
        for r in range(n+1):
            assert 4*((n-r)**2+n*r) == 3*d+(2*r-n)**2
    for x, y in product((0, 1), repeat=2):
        assert max(0, x+y-1) == x*y == min(x, y)
    print("Thresholds for sides 2 through 400 and the binary open interval: OK")


if __name__ == "__main__":
    lifted()
    singular()
    restore()
    pairs()
    thresholds()
