"""Finite checks for staged decoding, guard penalties and perturbations."""

if not __debug__:
    raise RuntimeError("Run these checks with Python assertions enabled.")

from fractions import Fraction as F
from itertools import product
from math import gcd, comb


def clip(x, m):
    return min(m, max(0, x))


def rounding(z, m):
    return (clip(2 * (z - m), m),
            min(clip(2 * z - m, m), clip(4 * m - 2 * z, m)))


def stopping(z, t, m):
    return (clip(8 * (z - t), m),
            min(clip(4 * (2 * z - t), m), clip(4 * (2 * t - z), m)))


def guards():
    seen = [0, 0, 0, 0]
    for k in range(-1024, 4097):
        z = F(k, 1024)
        a, g = rounding(z, 1)
        seen[0] += 1
        if 0 < a < 1:
            assert g == 1
            seen[1] += 1
        if z <= F(1, 2) or z >= 2:
            assert g == 0
        for d in (1, 2, 3, 5, 64, 65536):
            m = 1 + z / d
            if m <= 0:
                continue
            a, g = stopping(z, 1, m)
            seen[2] += 1
            if 0 < a < m:
                assert g == m
                seen[3] += 1
            if z <= F(1, 2) or z >= 2:
                assert g == 0
            if a == 0:
                assert m <= 2
            if a == m:
                assert m > 1
    print("Round and stop guard tests, totals and fractional subsets", seen)


def binary_searches():
    seen = [0, 0, 0]
    for q in (1, 2, 5, 8, 13):
        for k in range(-q * 128, q * 128 + 1):
            x = F(k, 128)
            for d in (2, 3, 4, 8, 16, 64):
                lo, hi = -q - 1, q + 1
                seen[0] += 1
                assert rounding(d * (x - lo), 1)[0] == 1
                assert rounding(d * (x - hi), 1)[0] == 0
                while hi - lo > 1:
                    mid = (lo + hi) // 2
                    a, g = rounding(d * (x - mid), 1)
                    if a == 1:
                        lo = mid
                    elif a == 0:
                        hi = mid
                    else:
                        assert g == 1
                        seen[1] += 1
                        break
                else:
                    assert abs(hi - x) <= 1
                    seen[2] += 1
    assert seen[0] == sum(seen[1:])
    print("Shifted searches, total, interrupted, saturated", seen)


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def difference(u, v):
    return tuple(a - b for a, b in zip(u, v))


def sup(v):
    return max(map(abs, v))


def row(d):
    # In dimension two, after normalizing by M, only one coordinate
    # needs approximation. Test all denominators up to 8 independently.
    m = sup(d)
    for lam in range(1, 9):
        alpha = [F(lam * x, m) for x in d]
        r = tuple(round(x) for x in alpha)
        if sup(difference(r, alpha)) <= F(1, 8):
            assert 4 * dot(r, d) >= 3 * m
            return r
    raise AssertionError(d)


def projection(y, r):
    det = dot(r, r)
    d = tuple(det * x - dot(r, y) * a for x, a in zip(y, r))
    k = gcd(*r)
    u = (-r[1] // k, r[0] // k)
    # Primitive generator u. uv^T is an integral retraction.
    v = next(v for v in product(range(-8, 9), repeat=2) if dot(v, u) == 1)
    g = tuple(a * dot(u, y) for a in v)
    assert dot(r, d) == 0
    assert dot(u, y) == dot(u, g) == F(dot(u, d), det)
    assert sup(g) <= 2 * 64 * sup(d)
    return d, g, det


def telescopes():
    words = list(product((0, 1), repeat=2))
    families = [tuple(w for j, w in enumerate(words) if h & (1 << j))
                for h in range(1, 16)]
    b = 16
    threshold = 2 * 8 * 128 * b
    objectives = set(product(range(-24, 25), repeat=2))
    for t in (threshold - 1, threshold, threshold + 1, 2 * threshold, 10**80):
        for signs in product((1, -1), repeat=2):
            for h in (-t, -t + 1, -33, -1, 0, 1, 33, t, 3 * t):
                objectives.add((signs[0] * t, signs[1] * (t + h)))
    seen = [0, 0, 0, 0]
    for y in sorted(objectives):
        chain = []
        d, g, k = y, y, 1
        for stage in range(2):
            if not sup(d):
                break
            r = row(d)
            chain.append((d, g, k, r))
            if stage == 0:
                d, g, k = projection(y, r)
            else:
                d, g = (0, 0), (0, 0)
        for family in families:
            optimum = max(dot(v, y) for v in family)
            for truncate in (False, True):
                seen[0] += 1
                active = family
                prev = max(active)
                total = dot(prev, y)
                for d, g, k, r in chain:
                    if truncate and sup(d) <= threshold:
                        seen[1] += 1
                        break
                    best = max(dot(r, v) for v in active)
                    new = tuple(v for v in active if dot(r, v) == best)
                    nxt = max(new)
                    for v in active:
                        h = difference(nxt, v)
                        assert dot(y, h) == dot(g, h) == F(dot(d, h), k)
                        if v not in new:
                            assert 4 * k * 8 * dot(y, h) >= 3 * sup(d)
                            if truncate:
                                assert dot(y, h) >= b
                                seen[3] += 1
                    total += dot(g, difference(nxt, prev))
                    assert total == dot(nxt, y)
                    assert max(dot(v, y) for v in new) == optimum
                    active, prev = new, nxt
                    seen[2] += 1
                if not truncate:
                    assert total == optimum
                else:
                    assert 0 <= optimum - total <= 4 * threshold
                    for v in family:
                        if v not in active:
                            assert total - dot(v, y) >= b
    print("Two-bit chains, total, early stops, stages, checked deletions", seen)


def asynchronous_errors():
    # A tie between 10 and 01. With the wrong global method the value 00
    # occurs in the expansion, despite both marginal bits being accurate.
    eps = F(1, 1 << 40)
    for t in (1, 16, 64, 128, 512, 2048, 8192):
        x = 1 << t
        unsafe = x * (eps + (1 - eps) / x) * ((1 - eps) + eps / x)
        if t >= 64:
            assert unsafe > (1 << (t - 41))
        p = eps / (x * x)
        # A telescoping update uses two opposite choices for each of the
        # two digits, then scales both error probabilities at the old t.
        pair = ((1 - p) + p * x) * ((1 - p) + p / x)
        assert abs(pair * pair - 1) <= 4 * eps / x
    print("Asynchronous tie errors, 7 exact trials through t=8192")


def perturbation():
    # At -1/2, 1+2x+x^k is exactly -2^(-k) for odd k.
    for k in range(1, 100, 2):
        x = F(-1, 2)
        assert 1 + 2 * x + x**k + F(1, 1 << k) == 0
        assert 1 + 2 * x + x**k + F(1, 1 << (k + 1)) != 0
    print("Dyadic perturbations that create a common factor, 50 instances")


def majority():
    # The polynomial used in Section 13.1, with exact rational input masses.
    tested = 0
    for size in range(1, 13):
        n = 2*size + 1
        for amplitude in (1, 2, 4, 8):
            for A in (4, 8, 17, 51):
                p = F(1, 1 << (A*amplitude))
                terms = [comb(n,j)*p**j*(1-p)**(n-j) for j in range(n+1)]
                assert sum(terms) == 1
                assert sum(terms[size+1:]) <= F(1, 1 << ((A+size)*amplitude))
                tested += 1
    print("Odd majority polynomials, normalization and error", tested)


def fixed_base():
    # Additional examples use repeated majority of three and a two-factor
    # clearing identity. These are variants of the construction in the text.
    amplified = 0
    for k in range(129):
        p, q = F(k, 128), F(128 - k, 128)
        for _ in range(5):
            old = min(p, q)
            p, q = p * p * (1 + 2 * q), q * q * (1 + 2 * p)
            assert p + q == 1
            assert 0 <= min(p, q) <= 3 * old * old
            amplified += 1
    def multiply(left, right):
        a, b = left
        c, d = right
        return a * c - 2 * b * d, a * d + b * c

    def power(base, exponent):
        result = (1, 0)
        while exponent:
            if exponent % 2:
                result = multiply(result, base)
            exponent //= 2
            base = multiply(base, base)
        return result

    cases = roots = 0
    # U = 1+x, V = 2+x^2, L = 3+x. The two zeros of V
    # are represented exactly via pairs a + b*sqrt(-2).
    for r in range(1, 8):
        n = 1 << r
        for k in range(1, 33):
            x = F(k, 3)
            u, v, ell = 1 + x, 2 + x * x, 3 + x
            P = (2 * u * v)**n
            Q = 2**n * u * v**(n - 1) * ell
            assert Q / P == (ell / u**n) / (v / u)
            assert 1 <= (Q + 1) / Q <= 1 + F(1, 2**n)
            cases += 1
        for x in ((-1, 0), (0, 1), (0, -1)):
            x2 = multiply(x, x)
            u, v, ell = (1 + x[0], x[1]), (2 + x2[0], x2[1]), (3 + x[0], x[1])
            P = power(multiply((2, 0), multiply(u, v)), n)
            Q = multiply((2**n, 0), multiply(u, multiply(power(v, n-1), ell)))
            assert P == (0, 0) and (Q[0] + 1, Q[1]) == (1, 0)
            roots += 1
    print("Fixed-base amplification, quotient and root checks", amplified, cases, roots)


if __name__ == "__main__":
    guards()
    binary_searches()
    telescopes()
    asynchronous_errors()
    perturbation()
    majority()
    fixed_base()
