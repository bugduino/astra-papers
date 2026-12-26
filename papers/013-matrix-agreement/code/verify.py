"""Finite illustrations for Matrix multiplication from partial agreement.
Use Python 3.10+ without -O. These checks do not prove the theorems.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from functools import cache, reduce
from operator import xor
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O so that assertions are enabled")


def basis(values, project=lambda x: x):
    """Keep actual lifted vectors whose projections form a basis."""
    pivots = {}
    chosen = []
    for value in values:
        v = project(value)
        while v:
            p = v.bit_length()
            if p not in pivots:
                pivots[p] = v
                chosen.append(value)
                break
            v ^= pivots[p]
    return chosen


def span(generators):
    out = [0]
    for v in generators:
        out += [x ^ v for x in out]
    return out


def rank(vectors):
    return len(basis(vectors))


def total(values):
    return reduce(xor, values, 0)


# Row-major binary 2 by 2 matrices, low bit first.
V = range(16)


@cache
def mul(a, b):
    return sum((sum((a >> (2*i+k) & 1)*(b >> (2*k+j) & 1)
                    for k in range(2)) % 2) << (2*i+j)
               for i, j in product(range(2), repeat=2))


def matrix_rank(x):
    return rank([x & 3, x >> 2])


def graph_trials():
    # A small penalty makes the dimension vs mass tradeoff visible at n=2.
    # Maximize mass^p / 2^dim instead of using floating point logarithms.
    rng = Random(2354)
    strict = repairs = tested = 0
    for run in range(40):
        weights = [rng.randrange(1, 6) for x in V]
        # Three or four fixed measurements, sometimes mixing entries.
        def pi(x):
            return (x ^ ((x >> 3) & 1)) & (7 if run % 2 else 15)

        indices = list(product(range(2), repeat=3))
        coeff = [pi(1 << (2*i+j)) for i, k, j in indices]
        f = [sum(((a >> (2*i+k)) & 1) << t
                 for t, (i, k, j) in enumerate(indices)) for a in V]
        g = [sum(((x >> (2*k+j)) & 1) << t
                 for t, (i, k, j) in enumerate(indices)) for x in V]
        # Perturb both encoders and include offsets on both sides.
        for table in (f, g):
            for i in rng.sample(list(V), 10):
                table[i] ^= 1 << rng.randrange(8)
        b, c = [[pi(rng.randrange(16)) if rng.randrange(4) == 0 else 0
                 for _ in V] for side in range(2)]

        def read(z):
            return total(v for i, v in enumerate(coeff) if z >> i & 1)

        hit = [[(b[a] ^ c[x] ^ read(f[a] & g[x])) == pi(mul(a, x))
                for x in V] for a in V]
        degrees = [Q(sum(row[x] for row in hit), 16) for x in V]
        rho = sum(p*m for p, m in zip(degrees, weights))/sum(weights)
        assert 0 < rho < 1

        def mass(t):
            return sum(weights[x] for x in t)

        seed_set = [x for x in V if degrees[x] >= rho/2]
        hits = [[x for x in seed_set if row[x]] for row in hit]
        a0 = max(V, key=lambda a: mass(hits[a]))
        initial = hits[a0]
        assert Q(mass(initial), sum(weights)) >= rho**2/4

        def lift(x):
            return x | (g[x] << 4)

        def diffs(t):
            return [lift(x) ^ lift(t[0]) for x in t[1:]]

        p = 1 + run % 5

        def score(t):
            return Q(mass(t)**p, 2**rank(diffs(t)))

        T = max((t for size in range(1, len(initial)+1)
                 for t in combinations(initial, size)), key=score)
        U = basis(diffs(T))
        strict += len(T) < len(initial)
        # Each chosen lift has independent x-coordinate. Enumerating its
        # span gives a linear section without assuming g is linear.
        lifts = span(basis(U, lambda z: z & 15))
        assert len({z & 15 for z in lifts}) == len(lifts)
        assert rank(z & 15 for z in U) == len(lifts).bit_length()-1

        def residual(a, z):
            return pi(mul(a ^ a0, z & 15)) ^ read((f[a] ^ f[a0]) & (z >> 4))

        good = []
        for a in V:
            part = [x for x in T if hit[a][x]]
            if not part:
                continue
            assert all(residual(a, lift(x)) == (b[a] ^ b[a0]) for x in part)
            r = rank(residual(a, z) for z in U)
            assert rank(diffs(part)) + r <= len(U)
            assert 2**r * mass(part)**p <= mass(T)**p
            if mass(part) >= rho*mass(T)/4:
                good.append(a)
        assert Q(len(good), 16) >= rho/4
        selected = basis(good, lambda a: a ^ a0)
        # Expand the basis errors in their own image bases.
        coord = []
        for a in selected:
            vectors = basis(residual(a, z) for z in lifts)
            repairs += len(vectors)
            table = {v: i for i, v in enumerate(span(vectors))}
            coord.append((vectors, table))
            for z, zz in product(lifts, repeat=2):
                assert table[residual(a, z ^ zz)] == (
                    table[residual(a, z)] ^ table[residual(a, zz)])
        for mask, z in product(range(1 << len(selected)), lifts):
            idx = [i for i in range(len(selected)) if mask >> i & 1]
            A = total(selected[i] ^ a0 for i in idx)
            encoded = total(f[selected[i]] ^ f[a0] for i in idx)
            error = total(v for i in idx for j, v in enumerate(coord[i][0])
                          if coord[i][1][residual(selected[i], z)] >> j & 1)
            assert pi(mul(A, z & 15)) == (read(encoded & (z >> 4)) ^ error)
            tested += 1
    assert strict and repairs
    print("Nonlinear encoders: 40 trials,", strict, "strict restrictions,",
          repairs, "error terms,", tested, "repaired pairs")


def spaces():
    subspaces = {frozenset([0])}
    for v in V:
        subspaces.update([s | frozenset(x ^ v for x in s) for s in subspaces])
    assert len(subspaces) == 67
    GL = [v for v in V if matrix_rank(v) == 2]
    for W in subspaces:
        b = [2-rank((v >> (2*i)) & 3 for v in W if v % (1 << (2*i)) == 0)
             for i in (0, 1)]
        assert sum(b) == 4-rank(W)
        for r in (1, 2):
            layer = [v for v in V if matrix_rank(v) == r]
            prob = Q(len(W.intersection(layer)), len(layer))
            assert prob**2 * 2**(sum(b)*r) <= (64*(r+1))**2
            for z in layer:
                assert {mul(mul(p, z), q) for p, q in product(GL, repeat=2)} == set(layer)
        if rank(W):
            assert rank(mul(mul(p, z), q) for p, q in product(GL, repeat=2)
                        for z in W) == 4
    def trace(v):
        return (v ^ (v >> 3)) & 1
    for p, q, a, x, z in product(GL, GL, V, V, V):
        assert trace(mul(mul(mul(mul(p, a), q), x), z)) == (
            trace(mul(mul(a, mul(q, x)), mul(z, p))))
    print("Binary 2 by 2: 67 spaces, 134 strata, 147456 trace identities")


def bounds():
    samples = 0
    for den in range(1, 65):
        for num in range(1, den+1):
            s = Q(num, den)
            j = -(-3 // s)
            n = -(-96 // s)
            assert (j*Q(99, 100)*s-2)*n-7*j >= 3
            assert (3*(1-3*j*s/50)-2)*n-21 >= 3
            assert s*s/512+s/128 <= s/100
            assert s*s/128+s/100 <= s/50
            assert 9*j*(1+128*(4/s+1)/s) <= 24000/s**3
            samples += 1
    print("Boundary arithmetic:", samples, "rational parameter pairs")


def workers():
    # The eight schoolbook scalar products over F_17. Code them at 17
    # evaluation points and decode from every set of 15 responders.
    q = 17
    def lagrange(nodes, t):
        out = []
        for i in nodes:
            a = 1
            for j in nodes:
                if i != j:
                    a = a * (t-j) * pow(i-j, -1, q) % q
            out.append(a)
        return out
    def dot(u, v):
        return sum(a*b for a, b in zip(u, v)) % q
    a, x = [4, 2, 1, 7], [5, 6, 8, 3]
    triples = list(product(range(2), repeat=3))
    left = [a[2*i+k] for i, j, k in triples]
    right = [x[2*k+j] for i, j, k in triples]
    rows = [lagrange(range(8), t) for t in range(q)]
    replies = [dot(row, left)*dot(row, right) % q for row in rows]
    count = 0
    for nodes in combinations(range(q), 15):
        values = [replies[i] for i in nodes]
        parts = [dot(lagrange(nodes, t), values) for t in range(8)]
        assert [(parts[i]+parts[i+1]) % q for i in range(0, 8, 2)] == [2, 13, 10, 10]
        count += 1
    print("Interpolation over F_17:", count, "sets of 15 workers")


if __name__ == "__main__":
    graph_trials()
    spaces()
    bounds()
    workers()
