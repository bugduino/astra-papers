"""Exact finite checks of the affine row argument and the retraction algorithm.

An integer represents a binary vector. Bit j is coordinate j.
A row (mask, rhs) is satisfied when the parity of x & mask equals rhs.
Use Python 3.10 or later. No third-party packages are required.
"""
from fractions import Fraction
from itertools import combinations, product
from random import Random


def require(test, message):
    if not test:
        raise AssertionError(message)


def forms(d):
    return tuple(product(range(1 << d), range(2)))


def fail(x, row):
    mask, rhs = row
    return ((x & mask).bit_count() & 1) ^ rhs


def phi(s):
    return Fraction(2 * s, 2 * s - 1)


def flats(d):
    """Enumerate nonempty affine subspaces by reduced equations and cosets."""
    for rank in range(d + 1):
        for pivots in combinations(range(d), rank):
            free = [(i, j) for i, p in enumerate(pivots)
                    for j in range(p + 1, d) if j not in pivots]
            for seed in range(1 << len(free)):
                rows = [1 << p for p in pivots]
                for bit, (i, j) in enumerate(free):
                    if (seed >> bit) & 1:
                        rows[i] |= 1 << j
                cells = [[] for _ in range(1 << rank)]
                for x in range(1 << d):
                    label = sum(((x & m).bit_count() & 1) << i
                                for i, m in enumerate(rows))
                    cells[label].append(x)
                for cell in cells:
                    yield tuple(cell)


def verify_cuts(d):
    rows = forms(d)
    checked = 0
    count = 0
    seen = set()
    for flat in flats(d):
        require(flat and flat not in seen, ("duplicate or empty", d, flat))
        seen.add(flat)
        count += 1
        s = len(flat)
        sizes = [sum(not fail(x, a) for x in flat) for a in rows]
        require(all(t in (0, s) or 2 * t == s for t in sizes), ("split", flat))
        require(2 * sum(sizes) == len(rows) * s, ("mean", flat))
        require(4 * sum(t * t for t in sizes) == len(rows) * s * (s + 1),
                ("second moment", flat))
        require(sum(map(phi, sizes)) == len(rows) * (phi(s) - int(s == 1)),
                ("potential", flat))
        checked += len(rows)
    return count, checked


def solve(d, rows):
    """Store an affine map by its origin and linear columns."""
    base, columns, ok = 0, [1 << j for j in range(d)], True

    def apply(x):
        y = base
        for j, col in enumerate(columns):
            if (x >> j) & 1:
                y ^= col
        return y

    for a in reversed(rows):
        toggle = next((col for col in columns
                       if fail(base ^ col, a) != fail(base, a)), 0)
        if not toggle and fail(base, a):
            ok = False
        columns = [col ^ toggle if fail(base ^ col, a) != fail(base, a) else col
                   for col in columns]
        if fail(base, a):
            base ^= toggle
    return ok, apply, ok and not any(columns)


def verify_system(d, rows):
    ok, apply, unique = solve(d, rows)
    universe = range(1 << d)
    truth = {x for x in universe if all(not fail(x, a) for a in rows)}
    require(ok == bool(truth), ("consistency", d, rows))
    require(unique == (len(truth) == 1), ("singleton", d, rows))
    if ok:
        require({apply(x) for x in universe} == truth, ("image", d, rows))
        require(all(apply(x) == x for x in truth), ("fixed points", d, rows))


def main():
    for d in range(6):
        count, checked = verify_cuts(d)
        print(f"d={d}  nonempty affine sets={count}  one-row cuts={checked}")
    total = 0
    for d in range(4):
        for length in range(4):
            for rows in product(forms(d), repeat=length):
                verify_system(d, rows)
                total += 1
    print(f"Exhaustive systems through dimension 3 and length 3: {total}")
    rng = Random(4004)
    for _ in range(1000):
        d = rng.randrange(4, 10)
        rows = [rng.choice(forms(d)) for _ in range(rng.randrange(2 * d + 1))]
        verify_system(d, rows)
    print("Seeded systems in dimensions 4 through 9: 1000")
    print("All checks passed.")


if __name__ == "__main__":
    main()
