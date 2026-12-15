"""Finite checks for the bounded hazard construction and its recoloring lemma.
Use python3 check_hazards.py. Only the standard library is needed.

Small full circuits store the complete masks and change one position per
restart, omitting the compression algorithm. Curve compression is tested
separately. Gate values are pairs of bitsets of stable ones and stable zeros,
evaluated on every selected truth table and partial word simultaneously.
"""
from functools import lru_cache
from itertools import product, combinations
import random

STAR, U, A, B = 2, 0, 1, 2


def completions(w):
    return [sum(x << i for i, x in enumerate(v)) for v in
            product(*[(0, 1) if b == STAR else (b,) for b in w])]


def hash_family(n, d):
    """For these tiny instances use a greedy list of maps."""
    sets = list(combinations(range(n), d))
    maps = list(product(range(d), repeat=n))
    out = []
    while sets:
        def good(h, indices):
            return len(set(h[i] for i in indices)) == d
        best = max(maps, key=lambda h: sum(good(h, i) for i in sets))
        out.append(best)
        rest = [i for i in sets if not good(best, i)]
        assert len(rest) < len(sets)
        sets = rest
    return out


class Data:
    def __init__(self, n, d, tables):
        self.n, self.d = n, d
        self.words = [w for w in product(range(3), repeat=n) if w.count(STAR) <= d]
        self.count = len(tables) * len(self.words)
        self.full = (1 << self.count) - 1
        self.zero, self.one = (0, self.full), (self.full, 0)
        self.expected = [0, 0]
        self.rails = [[[0, 0] for a in range(2)] for i in range(n)]
        self.table = [[0, 0] for _ in range(1 << n)]
        bit = 1
        for t in tables:
            for w in self.words:
                truth = set((t >> z) & 1 for z in completions(w))
                if len(truth) == 1:
                    self.expected[1 - next(iter(truth))] |= bit
                for i in range(n):
                    for a in (0, 1):
                        if w[i] != STAR:
                            self.rails[i][a][int(w[i] != a)] |= bit
                for j in range(1 << n):
                    self.table[j][1 - ((t >> j) & 1)] |= bit
                bit <<= 1
        assert bit == 1 << self.count
        self.gates = 0

    def land(self, vals):
        x, y = self.one
        for a, b in vals:
            x &= a
            y |= b
            self.gates += 1
        return x, y

    def lor(self, vals):
        x, y = self.zero
        for a, b in vals:
            x |= a
            y &= b
            self.gates += 1
        return x, y

    def function(self, values, cnf):
        """Conventional CNF or DNF. Constants supplied by the truth table."""
        inner, outer = (self.lor, self.land) if cnf else (self.land, self.lor)
        return outer(inner([t] + [values[i, ((j >> i) & 1) ^ cnf]
                                  for i in range(self.n)])
                     for j, t in enumerate(self.table))


def protocol(data, cnf):
    n, d = data.n, data.d
    maps = hash_family(n, d)
    AND, OR = data.land, data.lor
    stat = [0, 0, 0, 0]

    @lru_cache(None)
    def bisect(indices, a, b):
        assert a ^ b == 1
        if not indices:
            # Empty parity is 0. If Alice announced 1 her side is empty.
            stat[0] += 1
            return data.zero if a else data.one
        if len(indices) == 1:
            return data.rails[indices[0]][a]
        stat[1] += 1
        left = indices[:len(indices)//2]
        right = indices[len(left):]
        return OR(AND(bisect(left, x, y) if x != y else
                      bisect(right, a ^ x, b ^ y) for y in range(2))
                  for x in range(2))

    @lru_cache(None)
    def visit(h, g, mask, u, v):
        stat[2] += 1
        groups = {}
        for i, c in enumerate(mask):
            if c != U:
                group = (c, h[i] if c == A else g[i])
                groups[group] = groups.get(group, ()) + (i,)
        keys = sorted(groups)
        na = sum(k[0] == A for k in keys)

        def completed(parities):
            p = dict(zip(keys, parities))

            def leaf(i, a, astar, bstar):
                # Ordered pairs, including transcripts feasible on only one side.
                c = mask[i]
                if astar and (c == B or (c == U and (a or u == 0))):
                    return data.zero
                if bstar and (c == A or (c == U and ((1 - a) or v == 0))):
                    return data.one
                if not astar and not bstar:
                    return data.rails[i][a]
                assert astar != bstar
                if c != U:
                    k = (c, h[i] if c == A else g[i])
                    rest = tuple(j for j in groups[k] if j != i)
                    return bisect(rest, p[k] ^ a, p[k] ^ (1 - a))
                fresh = mask[:i] + (A if astar else B,) + mask[i+1:]
                stat[3] += 1
                return visit(h, g, fresh, u - astar, v - bstar)

            values = {(i, a): OR(AND(leaf(i, a, x, y) for y in (0, 1))
                                  for x in (0, 1))
                      for i in range(n) for a in range(2)}
            return data.function(values, cnf)
        # Bob announces A parities and Alice announces B parities.
        return AND(OR(completed(a + b)
                      for b in product(range(2), repeat=len(keys) - na))
                   for a in product(range(2), repeat=na))

    # Exercise all possible residual stable groups, also those that a
    # compressed mask (accidentally coloring further positions) can create.
    for size in range(n+1):
        for indices in combinations(range(n), size):
            for a in range(2):
                out = bisect(indices, a, 1-a)
                for j, w in enumerate(data.words):
                    if all(w[i] != STAR for i in indices):
                        b = sum(w[i] for i in indices) % 2
                        assert out[b != a] & (1 << j)
    z = OR(AND(visit(h, g, (U,)*n, d, d) for g in maps) for h in maps)
    assert z == tuple(data.expected), (n, d, cnf, (z[0] ^ data.expected[0]).bit_count())
    assert stat[0] > 0 and stat[2] > 0 and stat[3] > 0
    visit.cache_clear()
    return stat


def field_ops(k):
    """Polynomial-basis GF(2^k) with a modulus found by trial division."""
    q = 1 << k
    def remainder(n, den):
        while n.bit_length() >= den.bit_length():
            n ^= den << (n.bit_length() - den.bit_length())
        return n
    mod = next(d for d in range(q+1, 2*q, 2)
               if all(remainder(d, t) for t in range(3, 1 << (1+k//2), 2)))

    def mul(a, b):
        c = 0
        while b:
            if b & 1:
                c ^= a
            b >>= 1
            a <<= 1
            if a >= q:
                a ^= mod
        return c

    def power(a, t):
        ans = 1
        while t:
            if t & 1:
                ans = mul(ans, a)
            t >>= 1
            a = mul(a, a)
        return ans

    def interpolate(points):
        """One polynomial through consecutive parameters 0,...,len-1."""
        def coeffs(x):
            p = [1]
            den = 1
            for y in range(len(points)):
                if x != y:
                    den = mul(den, x ^ y)
                    p = [mul(a, y) ^ b for a, b in zip(p + [0], [0] + p)]
            scale = mul(points[x], power(den, q - 2))
            return [mul(a, scale) for a in p]
        out = [0]*len(points)
        for x in range(len(points)):
            out = [a ^ b for a, b in zip(out, coeffs(x))]
        return out

    def ev(p, x):
        out = 0
        for a in reversed(p):
            out = mul(out, x) ^ a
        return out
    return mul, power, interpolate, ev


def compression_tests():
    from math import ceil, log2
    rng = random.Random(924903)
    counts = tested = previous_collision = conflicting_parameters = 0

    for b in (2, 3, 4, 5, 6, 8):
        k, r = (16*b**5).bit_length(), ceil(b/log2(b+1))
        q = 1 << k
        mul, power, interp, ev = field_ops(k)
        l = 2 ** (b-1)
        def exp_vector(j):
            return [(j // ((b+1)**i)) % (b+1) for i in range(r)]
        exps = [exp_vector(j) for j in range(l)]
        assert len(set(map(tuple, exps))) == l

        def code(i, P):
            val = 0
            for j in range(i.bit_length()):
                if i >> j & 1:
                    term = 1
                    for a, e in zip(P, exps[j]):
                        if e:
                            term = mul(term, power(a, e))
                    val ^= term
            return val

        def randpoint():
            return [rng.randrange(q) for _ in range(r)]

        for t in range(50):
            n = 1 << l
            i = rng.randrange(n)
            others = [j for j in range(min(n, 2*b+1)) if j != i]
            if n > 2*b + 1:
                others = sorted({rng.randrange(n) for _ in range(3*b)} - {i})
            rng.shuffle(others)
            al = others[:b-1]
            bo = others[b-1:2*b-1]
            if t % 2 == 0 and al and bo:
                bo[-1] = al[0]
            slots = [i] + al + bo
            P = [0]*r if t % 3 == 0 else randpoint()
            old0 = code(i, P)
            theta = {old0: U}
            desired = [A]
            points = [P]
            for j in slots[1:]:
                v = code(j, P)
                theta.setdefault(v, rng.choice((A, B, U)))
                desired.append(theta[v])
                previous_collision += (v == old0)
                for _ in range(128):
                    W = randpoint()
                    if code(i, W) != code(j, W):
                        points.append(W)
                        break
                else:
                    raise AssertionError('no separating witness')
            curve = [interp(list(xs)) for xs in zip(*points)]
            def at(x):
                return [ev(p, x) for p in curve]
            assert all(at(x) == y for x, y in enumerate(points))
            # Directly evaluate the compositions at field parameters.
            bound = 2*b**3
            assert len(slots) <= 2*b and r*b*(len(slots)-1) <= bound
            for x in range(q):
                new = {}
                for j, a in zip(slots, desired):
                    v = code(j, at(x))
                    if new.setdefault(v, a) != a:
                        conflicting_parameters += 1
                        break
                else:
                    assert [new[code(j, at(x))] for j in slots] == desired
                    assert x <= len(slots)*(len(slots)-1)//2 * bound
                    break
            else:
                raise AssertionError('every parameter has a conflict')
            tested += len(slots)
            counts += 1
    assert previous_collision > 0 and conflicting_parameters > 0
    print('curve tests, slots, old collisions with i, rejected parameters:',
          counts, tested, previous_collision, conflicting_parameters)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so validation checks are active.")
    rng = random.Random(1691)
    count_all, count_sampled, gates = 0, 0, 0
    counts = [0, 0, 0, 0]
    for n in range(1, 5):
        tables = range(1 << (1 << n)) if n < 4 else rng.sample(range(1 << 16), 64)
        for d in range(1, n+1):
            data = Data(n, d, tables)
            for cnf in range(2):
                counts = [a + b for a, b in zip(counts, protocol(data, cnf))]
                if n < 4:
                    count_all += data.count
                else:
                    count_sampled += data.count
            gates += data.gates
    print('cases (CNF and DNF combined) n<=3 exhaustive, n=4 sampled:',
          count_all, count_sampled)
    print('empty parity, bisections, states, restarts:', *counts)
    print('bit-parallel AND or OR operations:', gates)
    compression_tests()


if __name__ == '__main__':
    main()
