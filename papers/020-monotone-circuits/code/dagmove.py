"""Finite local checks for the DAG move, independent of asymptotic mask lemmas."""
from itertools import product


def subs(mask):
    s = mask
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & mask


def rectangle(rows, cols):
    return sum(cols << (3 * i) for i in range(3) if rows & (1 << i))


def check_cover():
    children = [(r, c, rectangle(r, c)) for r, c in product(range(8), repeat=2)]
    cases = 0
    # Distinct weights on columns. Every permissible half witness has to use
    # the original rows or the original columns, including for nonnested edges.
    colweight = [sum(w for i,w in enumerate((2,5,11)) if c & (1 << i))
                 for c in range(8)]
    for x, y in product(range(1,8), repeat=2):
        parent = rectangle(x, y)
        for a,b in product(children, repeat=2):
            if parent & ~(a[2] | b[2]):
                continue
            cases += 1
            assert any(((r & x == x and 2 * colweight[c & y] >= colweight[y])
                       or (c & y == y and 2 * (r & x).bit_count() >= x.bit_count()))
                       for r,c,_ in (a,b))
    return cases


def check_game():
    # 3 output coordinates with 2 possible pointers in each coordinate.
    partial = [sum((1 << (2*i + v)) for i,v in enumerate(row) if v != -1)
               for row in product((-1,0,1), repeat=3)]
    def mapping(ptr):
        return {j//2:j for j in range(6) if ptr >> j & 1}
    cases = changed = adversarial_flip = 0
    for b,c in product(partial, repeat=2):
        prior, current = mapping(b), mapping(c)
        new, shared = mapping(c & ~b), mapping(c & b)
        different = prior.keys() & new.keys()
        for extra in subs(63 & ~(b | c)):
            t = b | extra
            assert not (c & ~b & t)
            for old in subs(t):
                for reply in subs(c & ~b):
                    kept = {i: (old >> j) & 1 for i,j in prior.items() if i in shared}
                    assert not (kept.keys() & new.keys())
                    for i,j in new.items():
                        assert i not in kept
                        kept[i] = reply >> j & 1
                        assert len(kept) <= len(current)
                    assert kept == {i:(old | reply) >> j & 1 for i,j in current.items()}
                    cases += 1
                    changed += bool(different)
                    adversarial_flip += any(kept[i] != (old >> prior[i] & 1)
                                            for i in different)
    return cases, changed, adversarial_flip


def check_column_max():
    # n=m=2. Enumerate all C, its labels, and every possible nonempty
    # residual subset of columns on that slice. Use eta=1/16, so all
    # maximizations and projection inequalities use integer 16th powers.
    words = range(16)
    pattern = {(t,b):sum(1 << y for y in words if y & t == b)
               for t in words for b in subs(t)}
    candidates = {d:[(t, mask, 15*t.bit_count()) for (t,_),mask in pattern.items()
                     if not (t & ~d)] for d in words}
    power = [k ** 16 for k in range(17)]
    cases = ties = 0
    for c in words:
        if c & 3 == 3 or c & 12 == 12:
            continue
        d = 15 & ~c
        for b in subs(c):
            for rem in subs(pattern[c,b]):
                if not rem:
                    continue
                cases += 1
                best, winners = 0, []
                for t,mask,shift in candidates[d]:
                    group = rem & mask
                    score = power[group.bit_count()] << shift
                    if score > best:
                        best, winners = score, []
                    if score == best:
                        winners.append((t,group))
                ties += len(winners) > 1
                assert best >= power[rem.bit_count()]
                # k is the smallest integer satisfying |rem|/16 >= 2^-k.
                k = 5 - rem.bit_count().bit_length()
                for t,group in winners:
                    count = group.bit_count()
                    assert count * (1 << (c | t).bit_count()) <= 16
                    assert (power[count] << (15*t.bit_count() + 16*k)) >= 16 ** 16
                    assert t.bit_count() <= 16 * k
                    for _,mask,shift in candidates[d & ~t]:
                        assert (power[(group & mask).bit_count()] << shift) <= power[count]
    return cases,ties


def check_row_max():
    # n=2, m=3. Exact test with m^(3a)=sqrt(2) (a=log_3(2)/6<1/8).
    rows = [1 << x | 1 << (3+y) for x,y in product(range(3),repeat=2)]
    groups = {i:sum(1 << j for j,x in enumerate(rows) if x & i == i)
              for i in range(64)}
    cases = ties = 0
    for rem in range(1,512):
        cases += 1
        score = {i:((mask & rem).bit_count() ** 2) << i.bit_count()
                 for i,mask in groups.items()}
        best = max(score.values())
        winners = [i for i in score if score[i] == best]
        ties += len(winners)>1
        assert best >= rem.bit_count() ** 2
        k = next(k for k in range(5) if (rem.bit_count() << k) >= 9)
        for i in winners:
            group = groups[i] & rem
            s, count = i.bit_count(), group.bit_count()
            assert count * 3 ** s <= 9
            assert (count ** 2 << (s + 2*k)) >= 81
            assert 9 ** s <= (1 << (s + 2*k))
            for p,mask in groups.items():
                if p & i:
                    continue
                assert ((group & mask).bit_count() ** 2 << p.bit_count()) <= count ** 2
    return cases, ties


print('Covering ordered child pairs on nonempty parents:', check_cover())
print('Game transitions, changed-index cases, changed reply cases:', check_game())
print('Row residuals, ties:', check_row_max())
print('Column residuals, ties:', check_column_max())
