"""Small exact examples for Two gate counts for weighted SAT. Run without -O."""

from itertools import product, permutations, combinations
from random import Random
from collections import Counter
from math import ceil, factorial
from fractions import Fraction as Q

rng = Random(882307)
cnt = Counter()


def bitrank(rows):
    piv = {}
    for x in rows:
        while x:
            t = x.bit_length() - 1
            if t not in piv:
                piv[t] = x
                break
            x ^= piv[t]
    return len(piv)


def menus():
    # Physical integer coordinates with F,A already fixed. Auxiliary
    # exteriors have differing prices with zero parity after settlement.
    # All named pairs are measured, not just rows attaining after the probe.
    for case in range(512):
        A = rng.getrandbits(9)

        def P(x):
            y = sum(((x & (A >> (3 * i))).bit_count() % 2) << i for i in range(3))
            return x | (y << 3)

        rules = []
        prev = []
        pairs = []
        for i in range(9):
            ell = rng.randrange(2, 7)
            rules.append(
                [
                    (
                        rng.getrandbits(3),
                        [rng.randrange(-5, 5) for j in range(i)],
                        rng.randrange(-8, 9),
                    )
                    for _ in range(ell)
                ]
            )
            prev.append(rng.randrange(ell))
            pairs.extend((i, e, f) for e, f in combinations(range(ell), 2))

        def vec(row, inputs):
            x, t, _ = row
            for b, u in zip(t, inputs):
                if b % 2:
                    x ^= u
            return x

        X = []
        ref = []
        for i, row in enumerate(rules):
            ref.append([vec(r, X) for r in row])
            X.append(ref[-1][prev[i]])
        W = [P(ref[i][e] ^ ref[i][f]) for i, e, f in pairs]
        assert bitrank(W) == bitrank(ref[i][e] ^ ref[i][f] for i, e, f in pairs)
        for j in range(6):
            sign = rng.choice((-1, 1))
            old = []
            U = []
            new = []
            z = []
            for i, rs in enumerate(rules):
                a = [
                    sign * ((P(x) >> j) & 1)
                    + sum(b * w for b, w in zip(t, new))
                    + 2 * o
                    for x, t, o in rs
                ]
                U.append(a)
                win = max(a)
                new.append(win)
                survive = [e for e, v in enumerate(a) if v == win]
                if prev[i] not in survive:
                    cnt["member changes"] += 1
                z.append((win - a[prev[i]]) % 2)
                if z[-1]:
                    cnt["nonzero corrections"] += 1
            # Reconstruct using the old rule and one bit per nonzero location.
            delta = []
            for i, h in enumerate(z):
                ts = rules[i][prev[i]][1]
                delta.append((h + sum(b * d for b, d in zip(ts, delta))) % 2)
                assert delta[-1] == (new[i] - (P(X[i]) >> j)) % 2
            for w, (i, e, f) in zip(W, pairs):
                t = rules[i][e][1]
                v = rules[i][f][1]
                reading = (U[i][e] - U[i][f]) % 2
                changes = sum((b - c) * d for b, c, d in zip(t, v, delta))
                assert ((w >> j) & 1) == (reading - changes) % 2
                cnt["pair recoveries"] += 1


def order_stats():
    # Simultaneous refinements. Expected payment over one fixed random
    # order, by enumerating the permutations for up to 7 named entries.
    for n in range(1, 8):
        for P in permutations(range(n)):
            before = n
            m = n
            for k in range(n, 0, -1):
                m = min(m, P[k - 1])
                if m < before:
                    cnt[("record", n, k)] += 1
                before = m
        for k in range(1, n + 1):
            # index k is smallest among suffix [k,n] with prob 1/(n+1-k).
            assert cnt.pop(("record", n, k)) * (n + 1 - k) == factorial(n)
        # Exact one-step changes under simultaneous removal by symmetry
        for j in range(1, n + 1):
            for m in range(1, j + 1):
                num = sum(P[0] >= m for P in permutations(range(j)))
                assert Q(num, factorial(j)) == 1 - Q(m, j)
                cnt["uniform-order checks"] += 1


def masks():
    # A toy sequential selector can spend all residual H-bit transcripts on
    # choosing a successful data word. Future settlement may depend on past.
    d, H, B = 3, 1, 4
    for _ in range(32):
        desc = set()
        for word in product(range(1 << d), repeat=B):
            history = 0
            ok = True
            mask = 0
            fields = []
            for j, x in enumerate(word):
                h = (x * (history + 1)).bit_count() % 2
                good = (history + 3 * j + h + _) % 3 != 0
                fields.append(h if good else x)
                if good:
                    mask |= 1 << j
                    pred = (history * 5 + h + _ + j) % (1 << d)
                    if pred != x:
                        ok = False
                        break
                history = (history << d) | x
            if ok and 2 * mask.bit_count() >= B:
                assert (mask, tuple(fields)) not in desc
                desc.add((mask, tuple(fields)))
        assert len(desc) <= 1 << (B + B * d - (d - H) * B // 2)
        cnt["decoded tuples"] += len(desc)
        cnt["mask cases"] += 1 << (B * d)


def risks():
    # Scaled eta. Exact DP over every adaptive p in {0,1/8,...,1}
    # where a predictable opportunity needs p >= 1/2.
    # horizon 64 with D>=8, P<1 and eta=1/2.
    from functools import lru_cache

    @lru_cache(None)
    def worst(t, d):
        if d >= 8:
            return Q(1)
        if t == 0:
            return Q(0)
        return max(
            [worst(t - 1, d)]
            + [(1 - Q(j, 8)) * worst(t - 1, d + 1) for j in range(4, 9)]
        )

    assert worst(64, 0) == Q(1, 256)
    cnt["adaptive states"] += worst.cache_info().currsize
    for eta in (Q(1, 2), Q(1, 7), Q(1, 2**24)):
        for H in range(8, 2048):
            P = ceil(eta * H / 32) - 1
            D = ceil(Q(H, 8))
            assert eta * D / 2 - P > eta * H / 32
            cnt["tail margins"] += 1


def negative_probes():
    # A toy version of the global test. A row is a binary mask on four bits.
    # All choices of three rows, including zeros and repeats.
    for rows in product(range(16), repeat=3):
        kernel = [
            x for x in range(16) if all((x & a).bit_count() % 2 == 0 for a in rows)
        ]
        assert len(kernel) == 1 << (4 - bitrank(rows))
        assert len(kernel) >= 2
        for word in kernel:

            def signed_score(y):
                return (word & y).bit_count() - ((~word) & y).bit_count()

            assert max(kernel, key=signed_score) == word
        cnt["kernel tests"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    menus()
    order_stats()
    masks()
    risks()
    negative_probes()
    print(sorted(cnt.items()))
