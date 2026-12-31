"""Small exhaustive checks for Study 023. Run with Python 3.10+ and assertions on."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product


def rank(rows):
    """Gaussian elimination over F_2, representing a row by the bits of an int."""
    pivots = {}
    for value in rows:
        while value:
            i = value.bit_length()
            if i not in pivots:
                pivots[i] = value
                break
            value ^= pivots[i]
    return len(pivots)


def parity(x):
    return x.bit_count() % 2


def transform(rows, x):
    return sum(parity(x & a) << j for j, a in enumerate(rows))


def frequencies():
    # Flatten the outer product u v^T in row order.
    return Counter(sum(((u >> i) & 1) * v << (2*i) for i in range(2))
                   for u, v in product(range(4), repeat=2))


def shifted_balls(law):
    # Repeated XOR convolution. Counts in the k-th distribution sum to 16^k.
    laws = [law]
    for _ in range(3):
        prev = laws[-1]
        laws.append({x: sum(law[z] * prev[x ^ z] for z in law)
                     for x in range(16)})
    count = 0
    worst = [0] * 4
    for basis in permutations(range(1, 16), 4):
        if rank(basis) != 4:
            continue
        count += 1
        images = [transform(basis, x) for x in range(16)]
        for center in range(16):
            weights = [(y ^ center).bit_count() for y in images]
            ball = [x for x in range(16) if weights[x] <= 1]
            assert sum(law[x] * weights[x] for x in range(16)) >= 16
            for i, dist in enumerate(laws):
                worst[i] = max(worst[i], sum(dist[x] for x in ball))
    assert count == 20160 and worst == [11, 130, 1688, 23776]
    print('Basis/translation pairs:', count * 16)
    print('Maximum radius-one counts, denominators 16^k for k=1..4:', worst)


def optimize(law, basis):
    # Every advice partition is represented up to exchanging its two cells.
    # A set of primary data strings is a 16-bit mask.
    full = (1 << 16) - 1
    odd = [sum(parity(x & j) << x for x in range(16)) for j in range(16)]
    probes = [odd[i] for i in (1, 2, 4, 8)]
    freq = {transform(basis, i): v for i, v in law.items()}

    def score(cell, i, budget):
        def majority(part):
            return abs(part.bit_count() - 2 * (part & odd[i]).bit_count())
        if budget == 0:
            return majority(cell)
        return max(majority(cell & p) + majority(cell & ~p) for p in probes)

    for t in (0, 1):
        def total(cell):
            return sum(v * (score(cell, i, t) + score(full ^ cell, i, t))
                       for i, v in freq.items())

        best = Fraction(max(map(total, range(1 << 15))), 256)
        p = Fraction(max(sum(v for i, v in freq.items()
                             if (i ^ z).bit_count() <= t) for z in range(16)), 16)
        assert best == (Fraction(77, 128), Fraction(7, 8))[t]
        assert best**2 <= 2 * p
        print('Basis', basis, 'budget', t, 'optimal correlation', best,
              'bound on square', 2 * p)


def cover_two(rows):
    # Assign each label to one of two lists. A maximal independent subset of
    # each side gives the most coverage for that assignment. Unused rows
    # can be assigned anywhere without decreasing either rank.
    return max(rank(x for i, x in enumerate(rows) if mask >> i & 1)
               + rank(x for i, x in enumerate(rows) if not (mask >> i & 1))
               for mask in range(1 << len(rows)))


def mixed_blocks():
    # Two independent blocks with a=1, b=2, s=1. The output is two bits.
    count, worst = 0, Fraction()
    for size in range(1, 5):
        for family in combinations(range(1, 16), size):
            if rank(family) != size:
                continue
            count += 1
            counts = [cover_two([parity(x & v & 3) + 2 * parity(x & v & 12)
                                 for x in family]) for v in range(16)]
            # At the left limit delta -> 1/2 - j/size, the strict event
            # contains exactly the outcomes with coverage <= j.
            for j in range((size + 1) // 2):
                bad = sum(y <= j for y in counts)
                assert bad**(8*size) * 2**((size - 2*j)**2) <= 16**(8*size)
            worst = max(worst, Fraction(sum(4*y < size for y in counts), 16))
    assert count == 1380 and worst == Fraction(1, 2)
    print('Independent families:', count, 'largest failure fraction:', worst)


def examples():
    for n in range(1, 6):
        sizes = [v.bit_count() for v in range(1 << n)]
        assert sum(n*x for x in sizes)*2 == 2**n*n*n
        assert sum(x*y for x in sizes for y in sizes)*4 == 4**n*n*n
    rows, columns = 0b0101, 0b0110
    assert rows.bit_count()*columns.bit_count() == 4
    assert 4*columns.bit_count() == 8
    print('Coordinate costs and the four-by-four example passed.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are enabled")
    examples()
    distribution = frequencies()
    shifted_balls(distribution)
    for coordinates in [(1, 2, 4, 8), (3, 6, 12, 8)]:
        optimize(distribution, coordinates)
    mixed_blocks()
