"""Exact finite checks for Higher moments and the sign-rank of pattern matrices.

All arithmetic relevant to an assertion is rational or integral.
The halving example checks a relaxed cap, independent of the existence
proof of the exact cap in Lemma 2.4. No optimizer for sign-rank is used.
"""

from fractions import Fraction as F
from itertools import product, combinations, groupby
from math import prod, comb
from random import Random
from functools import reduce
from operator import xor

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

rng = Random(23342026)


def cube(n):
    return list(product((-1, 1), repeat=n))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def rank(A):
    """Ordinary row rank computed by exact elimination."""
    B = {}
    for row in A:
        z = list(map(F, row))
        for i in B:
            if z[i]:
                z = [a - z[i] * b for a, b in zip(z, B[i])]
        if any(z):
            j = next(j for j, t in enumerate(z) if t)
            B[j] = [t / z[j] for t in z]
    return len(B)


def check_scale(A, S=None):
    """Exercise signed normalization by halving columns above twice the target."""
    r = rank(A)
    m = len(A[0])
    h = min(sum(bool(x) for x in a) for a in A)
    assert h and r
    w = [F(1)] * m
    changed = set()
    for it in range(5000):
        B = []
        for a in A:
            v = [x * y for x, y in zip(w, a)]
            s = sum(map(abs, v))
            B.append([x / s for x in v])
        caps = [max(map(abs, col)) for col in zip(*B)]
        assert sum(caps) <= r
        assert min(caps) * m <= r
        assert len(changed) < h and all(caps[j] * h > r for j in changed)
        if max(caps) * h <= 2 * r:
            break
        j = caps.index(max(caps))
        w[j] /= 2
        changed.add(j)
    else:
        raise AssertionError("guard")
    assert rank(B) == r
    if S:
        assert all(x * s == abs(x) for b, c in zip(B, S) for x, s in zip(b, c))
        H = [[dot(b, c) for c in S] for b in B]
        assert all(H[i][i] == 1 for i in range(len(B)))
        assert any(len(B) * row[i] ** 2 <= r * dot(row, row) for i, row in enumerate(H))
        assert rank(H) <= r and len(B) ** 2 <= r * sum(dot(x, x) for x in H)
    return it


# Signed bases are essential. Absolute values can change rank.
A = [[1, 1, 1], [1, -1, 2], [2, 0, 3]]
assert rank(A) == 2 and rank([list(map(abs, a)) for a in A]) == 3
updates = []
for t in range(18):
    d = t % 3 + 1
    V = [[rng.randint(-4, 4) for j in range(32)] for _ in range(d)]
    U = [[rng.choice([-2, -1, 1, 2]) for j in range(d)] for _ in range(7)]
    A = [
        [dot(u, v) * 2 ** (35 if j == t else 0) for j, v in enumerate(zip(*V))]
        for u in U
    ]
    updates.append(check_scale(A))
print("signed scaling, matrices and halvings", len(updates), sum(updates))
for k in range(1, 6):
    X = cube(2 * k)
    E = list(product(range(k), repeat=2))
    C = [[x[i] * x[k + j] for x in X] for i, j in E]
    assert rank(C) == k * k
    tree = [t for t, (i, j) in enumerate(E) if not i or not j]
    for s in (-1, 1):
        A = [[x[i] + s * x[k + j] for x in X] for i, j in E]
        assert rank(A) == 2 * k - 1 and all(
            bool(a) == (b == s) for v, w in zip(A, C) for a, b in zip(v, w)
        )
        realized = {tuple(C[t][j] for t in tree) for j in range(len(X))}
        assert len(realized) == 2 ** (2 * k - 1)
    for (i, j), chi in zip(E, C):
        a = [1] * (4 * k)
        a[2 * k + i] = a[3 * k + j] = -1
        for x, t in zip(X, chi):
            y = x + tuple(-u for u in x)
            assert prod(y) == prod(a) == 1 and dot(a, y) == 2 * (x[i] + x[k + j])
            assert (dot(a, y) != 0) == (t == 1)
    if k == 2:
        u = [1, 1, 1, -1]
        A = []
        for h, c in enumerate(zip(*C)):
            signs = [a * b for a, b in zip(c, u)]
            a = [
                s * signs.count(-t) * (2**60 if h == 0 else 1) for s, t in zip(c, signs)
            ]
            assert dot(a, u) == 0 and min(x * y for x, y in zip(a, c)) > 0
            A.append(a)
        A = list(zip(*A))
        assert rank(A) == 3
        print("strict sign compression, k=2, rank 3, halvings", check_scale(A, C))
print("index supports, tree restrictions and balanced-slice embedding, k=1..5")
# Coupled magnitudes for two blocks. AND with strict signs has a low-rank separator.
X = cube(8)
I = list(product(range(2), repeat=4))
A = []
S = []
T = []
for i, j, h, l in I:
    a = []
    s = []
    t = []
    for q, x in enumerate(X):
        b = x[i] * x[j + 2]
        c = x[h + 4] * x[l + 6]
        a.append(
            (1 + (x[0] + x[6] + 3) ** 2) * (b == c == 1) * (2**30 if q == 0 else 1)
        )
        s.append(b * c)
        t.append(b + c - 1)
        assert bool(a[-1]) == (t[-1] > 0)
    A.append(a)
    S.append(s)
    T.append(t)
assert rank(T) <= 9 and rank(A) == 16
print(
    "two-block rank, strict separator rank and halvings",
    rank(A),
    rank(T),
    check_scale(A, S),
)
for p in range(1, 32):
    assert all(
        comb(2 * p, 2 * j) <= comb(p, j) * (2 * p - 1) ** j for j in range(p + 1)
    )


def subsets(n):
    return [s for l in range(n + 1) for s in combinations(range(n), l)]


def chi(x, S):
    return prod(x[j] for j in S)


def pattern(n, T, phi, d):
    # No exponent or mask factors are absorbed in constants here.
    X = cube(n * T)
    masks = cube(n)
    sets = subsets(n)
    rows = list(product(product(range(T), repeat=n), masks))
    M = len(rows)
    m = len(X)
    mu = sum(abs(phi(w)) for w in masks)
    hat = {S: F(sum(phi(w) * chi(w, S) for w in masks), mu) for S in sets}
    assert min(len(S) for S in sets if hat[S]) == d
    assert min(abs(phi(w)) for w in masks) > 0
    data = [
        [phi(tuple(w[j] * x[T * j + I[j]] for j in range(n))) for x in X]
        for I, w in rows
    ]
    for trial in range(4):
        z = [rng.randrange(-5, 6) for _ in rows]
        q = [F(len(masks) * dot(z, v), mu) for v in zip(*data)]
        coef = {}
        for S in sets:
            for J in product(range(T), repeat=len(S)):
                A = tuple(j * T + t for j, t in zip(S, J))
                val = hat[S] * sum(
                    zz * chi(w, S)
                    for zz, (I, w) in zip(z, rows)
                    if tuple(I[j] for j in S) == J
                )
                assert val == sum(a * chi(x, A) for a, x in zip(q, X)) / m
                coef[A] = val
        assert sum(v * v for v in coef.values()) == sum(x * x for x in q) / m
        for p in (1, 2, 3):
            energy = sum(v * v * (2 * p - 1) ** len(S) for S, v in coef.items())
            rhs = (
                M
                * dot(z, z)
                * max(hat[S] ** 2 * F(2 * p - 1, T) ** len(S) for S in sets)
            )
            assert sum(x ** (2 * p) for x in q) / m <= energy**p and energy <= rhs
    print("exact Walsh, Parseval and even moments", n, T, d, M, m)


pattern(2, 4, lambda w: prod(w), 2)
pattern(4, 2, lambda w: w[0] * (1 if sum(w[1:]) > 0 else -1), 2)
pattern(3, 3, lambda w: w[0] * w[1] * (3 + 2 * w[2]), 2)
# A threshold-degree-two example with no full-support degree-two dual.
f = lambda a, b, c: a if a == b else a * c
for a, b, c in cube(3):
    assert (a + b) * f(a, b, c) >= 0 and (a + b + a * c) * f(a, b, c) > 0
assert all(
    sum(f(a, -a, c) * (1, a, -a, c)[j] for a, c in cube(2)) == 0 for j in range(4)
)
print("strict vs weak threshold control passed")


# Corollary 3.3 and Proposition 4.2.
def level(n, a, j):
    return sum(
        (-1) ** i * comb(j, i) * comb(n - j, a - i) for i in range(j + 1) if i <= a
    ) / F(comb(n, a))


def profile(n):
    count = 0
    coeff = [[level(n, a, j) for a in range(n + 1)] for j in range(n + 1)]
    for f in product((-1, 1), repeat=n + 1):
        runs = [list(g) for k, g in groupby(range(n + 1), key=f.__getitem__)]
        d = len(runs) - 1
        masses = [F(0)] * (n + 1)
        for t in product(*runs):
            w = [F(1, prod(abs(i - j) for j in t if i != j)) for i in t]
            for i, v in zip(t, w):
                masses[i] += v / sum(w)
        assert min(masses) > 0
        for j in range(d):
            assert sum(v * t * c for v, t, c in zip(masses, f, coeff[j])) == 0
        for a in range(n + 1):
            assert f[a] * f[0] * prod(2 * g[0] - 1 - 2 * a for g in runs[1:]) > 0
        count += 1
    return count


print("symmetric profiles including constants, n=1..8", sum(map(profile, range(1, 9))))


def limited(k, p):
    N = sum(comb(2 * k, j) for j in range(4 * p))
    h = N.bit_length()
    assert 2 ** (h - 1) <= N < 2**h
    a = []
    for i in range(2 * k):
        used = {reduce(xor, J, 0) for j in range(4 * p) for J in combinations(a, j)}
        a.append(next(s for s in range(2**h) if s not in used))
    assert all(
        reduce(xor, J, 0) > 0 for j in range(1, 4 * p + 1) for J in combinations(a, j)
    )
    print("limited independence, k,p,bits", k, p, h)


for k, p in [(5, 1), (8, 2), (10, 2)]:
    limited(k, p)
for N in range(4, 110):
    for t in range(N + 1):
        k = min(t, N - t) // 2
        assert 0 <= t - 2 * k <= N - 4 * k
print("padding feasibility for all target distances, N=4..109")
# Lower bound from the introduction. Cross multiply before taking roots.
assert 10000**20 > 88000**11 * 19**20

# Parity answers and the mask restriction in Corollary 4.1.
for q in range(1, 6):
    for bits in cube(2 * q):
        signs = [bits[2 * i] * bits[2 * i + 1] for i in range(q)]
        assert (prod(bits) == 1) == (signs.count(-1) % 2 == 0)
        for mask in cube(2 * q):
            assert prod(x * y for x, y in zip(bits, mask)) == prod(mask) * prod(bits)
print("oracle parity and mask signs for q=1..5")


# Version 2. Amano's dyadic vectors, with a common power of two on each
# side so that every computation is integral. Columns always use the full
# pair of lists. The last row block need not have the requested width.
def block_test(k, b):
    inputs = cube(k)
    total = 0
    matrix = []
    for first in range(0, k, b):
        h = min(b, k - first)
        patterns = [(1,) + w for w in cube(h - 1)]
        q = len(patterns)
        assert q == 2 ** (h - 1)
        length = k + q - 1
        total += length

        def vector(i, signs):
            return [
                signs[s - i] << (4 * length**2 - (s - 2 * i) ** 2)
                if 0 <= s - i < len(signs) else 0
                for s in range(length)
            ]

        def column(u, v):
            sigma = v[first]
            a = patterns.index(tuple(sigma * x for x in v[first:first + h]))
            return vector(a, [sigma * x for x in u])

        columns = [column(u, v) for v in inputs for u in inputs]
        for i in range(k):
            for j in range(h):
                row = vector(i, [w[j] for w in patterns])
                values = [dot(row, c) for c in columns]
                assert all(
                    value * u[i] * v[first + j] > 0
                    for value, (v, u) in zip(values, product(inputs, repeat=2))
                )
                # At fixed v, reconstruct the row from its linear coefficients.
                m = len(inputs)
                for start in range(0, m * m, m):
                    part = values[start:start + m]
                    coeff = [dot(part, x) for x in zip(*inputs)]
                    assert all(dot(coeff, u) == m * y for u, y in zip(inputs, part))
                matrix.append(values)
    assert total <= ((k + b - 1) // b) * (k + 2 ** (b - 1) - 1)
    actual = rank(matrix)
    assert actual <= total
    print("Amano blocks, k,b,entries,dimension,actual rank", k, b,
          k**2 * 4**k, total, actual)


for k, b in [(2, 1), (2, 2), (3, 2), (4, 3), (4, 4), (5, 2)]:
    block_test(k, b)
assert 4 * (16 + 2**3 - 1) == 92


def degree_test(d):
    # A test family of degree d. Positive v-dependent factors are shared
    # across each u-fiber. Divide them out to get conditional mean one.
    k = 3
    inputs = cube(k)
    m, M = len(inputs), k * k
    pairs = list(product(range(k), repeat=2))
    H, A = [], []
    for i, j in pairs:
        row = []
        for v in inputs:
            scale = 3 + v[i] - v[j]
            f = [
                u[i] * v[j] * prod(2 + u[(i + h) % k] * v[(j + h) % k]
                                    for h in range(1, d))
                for u in inputs
            ]
            raw = [scale * y for y in f]
            assert all(y * u[i] * v[j] > 0 for u, y in zip(inputs, raw))
            g = F(sum(map(abs, raw)), m)
            assert g == scale * 2 ** (d - 1)
            part = [F(y, g) for y in raw]
            assert sum(map(abs, part)) == m
            assert sum(y**2 for y in part) <= m * 3 ** (2 * d)
            row.extend(part)
        A.append(row)
        H.append([F(sum(y * u[h] * v[l] for y, (v, u) in
                        zip(row, product(inputs, repeat=2))), m**2)
                  for h, l in pairs])
    assert all(H[a][a] == 1 for a in range(M))
    assert rank(H) <= rank(A)
    max_sq = max(dot(z, z) for z in H)
    assert M <= rank(H) * max_sq
    for p in (1, 2, 3):
        assert max_sq**p <= (3 * (4 * d - 1) * (2 * p - 1))**p * M


for d in (1, 2, 3):
    degree_test(d)
print("one-list degree checks, k=3 and d=1..3")
print("all finite checks passed")
