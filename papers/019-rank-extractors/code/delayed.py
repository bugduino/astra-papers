"""Finite stress tests of the delayed-delivery proof. Standard library only."""
from itertools import product
from random import Random
from fractions import Fraction


def mv(rows, x):
    return sum(((r & x).bit_count() & 1) << i for i, r in enumerate(rows))


def tr(rows, n):
    return tuple(mv(rows, 1 << i) for i in range(n))


def compose(a, b):
    # Rows of a times rows of b.
    def one(mask):
        result = 0
        while mask:
            i = mask & -mask
            result ^= b[i.bit_length() - 1]
            mask ^= i
        return result
    return tuple(map(one, a))


def plus(a, b):
    assert len(a) == len(b)
    return tuple(i ^ j for i, j in zip(a, b))


def ker(a, n):
    return {i for i in range(1 << n) if mv(a, i) == 0}


def image(a, u):
    return {mv(a, i) for i in u}


def dim(u):
    c = len(u)
    assert c > 0 and c & (c - 1) == 0
    return c.bit_length() - 1


def exhaustive_update(quotas=(0, 1, 2)):
    # Coordinates on W allow the pairing to be any d by d matrix.
    n = 2
    count, decrease, tight = 0, 0, 0
    for pi in product(range(1 << n), repeat=n):
        right, left = ker(pi, n), ker(tr(pi, n), n)
        for q in quotas:
            factors = list(product(range(1 << n), repeat=q))
            for u, v in product(factors, repeat=2):
                new = plus(pi, compose(tr(v, n), u))
                gain = dim(right) - dim(ker(new, n))
                lower = dim(image(u, right)) + dim(image(v, left)) - q
                assert gain >= lower
                count += 1
                decrease += gain < 0
                tight += gain == lower
    return count, decrease, tight


def filtration(radicals, active, Ts, deliveries, t):
    # All radical coordinates are restricted to W or the output dual.
    F = {x for x in radicals[t] if not mv(active[t], x)}
    hidden = dim(F)
    bound = positive = recovered = 0
    for k in reversed(range(t)):
        assert F <= radicals[k + 1]
        projected = image(active[k], F)
        Fprev = {x for x in F if not mv(active[k], x)}
        assert dim(F) - dim(Fprev) == dim(projected)
        U = {v for v in image(active[k], radicals[k + 1]) if not mv(Ts[k], v)}
        before = dim(U)
        for h in range(k + 2, t + 1):
            if (k, h) in deliveries:
                U = {v for v in U if not mv(deliveries[k, h], v)}
        assert projected <= U
        positive += dim(projected) > 0
        recovered += before - dim(U)
        bound += dim(U)
        F = Fprev
    assert F == {0} and hidden <= bound
    return hidden > 0, positive > 1, recovered > 0, hidden == bound and hidden > 0


def exhaustive_short():
    # P0=Q0=I. First update has arbitrary pi1. Each side then compresses
    # to one row, takes an arbitrary update, and stacks a delayed row at t=2.
    # The other side's active row is the arbitrary left factor at update 2.
    # Transposition covers both roles. D can be any binary row.
    n = 2
    count = nonzero = multi = strict_recovery = tight = 0
    for pi1 in product(range(4), repeat=2):
        X1 = ker(pi1, 2)
        for p, q, t, b in product(range(4), range(4), range(2), range(4)):
            pi2 = plus(pi1, compose(tr((q,), n), (p,)))
            X2 = ker(pi2, n)
            active = [(1, 2), (p,), (p * t, b)]
            vals = filtration([set(range(4)), X1, X2], active, [(p,), (t,)], {(0, 2): (b,)}, 2)
            count += 1
            nonzero += vals[0]
            multi += vals[1]
            strict_recovery += vals[2]
            tight += vals[3]
    return count, nonzero, multi, strict_recovery, tight


def random_long():
    r = Random(485081612)
    def matrix(height, width):
        return tuple(r.randrange(1 << width) for _ in range(height))
    count = nonzero = multi = strict_recovery = tight = changing = 0
    for _ in range(1200):
        n = r.randrange(2, 8)
        m = n + r.randrange(3)
        W = matrix(m, n)
        while ker(W, n) != {0}:
            W = matrix(m, n)
        pi = (0,) * n
        P = [[W], [tuple(1 << j for j in range(n))]]
        X = [[set(range(1 << n))], [set(range(1 << n))]]
        T, D = [[], []], [{}, {}]
        for t in range(1, 10):
            q = r.randrange(n + 1)
            u, v = [compose(matrix(q, len(p[-1])), p[-1]) for p in P]
            pi = plus(pi, compose(tr(v, n), u))
            X[0].append(ker(pi, n))
            X[1].append(ker(tr(pi, n), n))
            for s in (0, 1):
                previous = P[s][-1]
                T[s].append(matrix(r.randrange(1, 4), len(previous)))
                rows = compose(T[s][-1], previous)
                for a in (1, 2, 4, 8):
                    k = t - a - 1
                    if k < 0:
                        continue
                    d = matrix(r.randrange(3), len(P[s][k]))
                    D[s][k, t] = d
                    rows += compose(d, P[s][k])
                P[s].append(rows)
                vals = filtration(X[s], P[s], T[s], D[s], t)
                count += 1
                nonzero += vals[0]
                multi += vals[1]
                strict_recovery += vals[2]
                tight += vals[3]
                changing += bool(X[s][-1] - X[s][-2])
    return count, nonzero, multi, strict_recovery, tight, changing


def adversarial_tape():
    # Stronger stress than independently sampling events. For every duration,
    # forbid as many surviving continuations as possible for each earlier prefix.
    # Toy conditional cap 8^-duration, 8 symbols per time, 2 events per duration.
    # The prefix-assigned events can be computed given the earlier policy.
    good = [()]
    ratios = []
    for t in range(1, 8):
        extended = [p + (b,) for p in good for b in range(8)]
        for duration in sorted([a for a in (1, 2, 3, 5) if a <= t]):
            for side in range(2):
                used = set()
                keep = []
                for p in extended:
                    prefix = p[:-duration]
                    if prefix in used:
                        keep.append(p)
                    else:
                        used.add(prefix)
                extended = keep
        ratios.append(Fraction(len(extended), 8 * len(good)))
        assert ratios[-1] >= Fraction(1, 2)
        good = extended
    return ratios


def check_constants():
    for i in range(100):
        a = 1 << i
        z = a // 2
        A = 673 + 16 * z
        assert A <= 689 * (a-z)
        assert -2*A + 16*(a-z) <= -8*a
        assert -512 - 16*z + A//2 <= -2*a
    # Negative control. The basic tree estimate alone falls short of
    # the informal 2^(-10a) at a=1024, although 2^(-8a) is sufficient.
    a = 1024
    z = a // 2
    assert -2*(673 + 16*z) + 16*(a-z) > -10*a
    assert Fraction(2, 1024) + Fraction(2, 64) + Fraction(1, 16) < Fraction(1, 8)
    assert Fraction(1, 127) < Fraction(1, 2)


if __name__ == '__main__':
    check_constants()
    print('Constant checks passed.')
    print('All updates (total, decreases, tight bounds)', exhaustive_update())
    print("Square updates (total, decreases, tight bounds)", exhaustive_update((2,)))
    print('Two-stage histories (total, nonzero, multi-piece, recovery, tight positive)', exhaustive_short())
    print('Random stages (total, nonzero, multi-piece, recovery, tight positive, new directions)', random_long())
    print('Adversarial tape survival fractions', *adversarial_tape())
