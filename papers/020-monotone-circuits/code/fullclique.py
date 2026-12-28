"""Finite audits for the graph pigeonhole reduction. Run using Python 3.10+."""
from itertools import product, combinations
from collections import Counter


def subsets(indices):
    for q in range(len(indices)+1):
        yield from combinations(indices, q)


def check_matchings():
    # zeta=2/5, c=80, k=81 gives r=4 and s=64. Three special
    # pigeons have narrow lists. Every other pigeon can use every hole.
    c, k, r, s = 80, 81, 4, 64
    lists = ({0, 1}, {0, 1, 2}, {0, 1, 3})
    h = len(lists)
    spec = set(range(4))
    generic = c - len(spec)
    rich = k - h
    assert h < r and c > s + 2*r
    # Any subset containing a rich pigeon has all c neighbors, even
    # across the second expansion range. It never gives a tight set.
    assert c - s > r
    for I in subsets(tuple(range(h))):
        assert len(set().union(*(lists[i] for i in I))) >= len(I)
    # Orbit key. A gives special-pigeon assignments (-1 for absent).
    # B gives special holes assigned to rich pigeons. n counts generic
    # holes assigned to rich pigeons. The latter and rich pigeons
    # are interchangeable, independently.
    def analyze(A, B, n):
        used = [v for v in A if v != -1] + list(B)
        if len(set(used)) != len(used) or len(used)+n > s:
            return None
        assert 0 <= n <= generic and len(B)+n <= rich
        unassigned = tuple(i for i, a in enumerate(A) if a < 0)
        free = spec - set(used)
        tight = []
        for I in subsets(unassigned):
            f = set().union(*(lists[i] for i in I)) & free
            if len(f) < len(I):
                return None
            if len(f) == len(I):
                tight.append((frozenset(I), f))
        return free, tight, unassigned, n+len(used)
    result = Counter()
    for A in product(*[[-1]+sorted(holes) for holes in lists]):
        for B0 in subsets(tuple(sorted(spec))):
            B = frozenset(B0)
            for n in range(s+1):
                state = analyze(A, B, n)
                if state is None:
                    continue
                free, tight, unassigned, count = state
                result['state_orbits'] += 1
                if count == s:
                    result['orbits_at_capacity'] += 1
                # Check every one-assignment erasure up to symmetry.
                for i, x in enumerate(A):
                    if x >= 0:
                        assert analyze(A[:i]+(-1,)+A[i+1:], B, n) is not None
                        result['erase_orbits'] += 1
                for x in B:
                    assert analyze(A,B-{x},n) is not None
                    result['erase_orbits'] += 1
                if n:
                    assert analyze(A,B,n-1) is not None
                    result['erase_orbits'] += 1
                if count == s:
                    continue
                assert len(B)+n < rich and n < generic
                for p in (*unassigned,h): # p=h is a fresh rich pigeon
                    result['query_orbits'] += 1
                    relevant = [I for I,f in tight if p not in I]
                    union = frozenset().union(*relevant)
                    blocked = set().union(*(lists[i] for i in union)) & free
                    assert len(union) < r and len(union) == len(blocked)
                    if any(I&J and I-J and J-I for I,J in combinations(relevant, 2)):
                        result['queries_with_crossing_tight_sets'] += 1
                    options = ((lists[p]&free) if p<h else free|{-2})
                    assert options - blocked
                    for x in options:
                        if p < h:
                            new = analyze(A[:p]+(x,)+A[p+1:], B, n)
                        elif x == -2: # generic new hole
                            new = analyze(A, B, n+1)
                        else:
                            new = analyze(A, B|{x}, n)
                        # Even the converse holds. Hitting a tight set
                        # necessarily breaks the invariant.
                        assert (new is not None) == (x not in blocked)
                        result['legal_replies' if new else 'blocked_replies'] += 1
    assert result['queries_with_crossing_tight_sets'] > 0
    return dict(result)


def check_projection(lists, m=2, padding=1):
    k, b = len(lists), len(lists[0])
    c = len(set().union(*lists))
    assert 2 <= c < k and all(len(L)==b for L in lists)
    edges = list(combinations(range(m*k+padding),2))
    rows = []
    for x in product(range(m), repeat=k):
        chosen = tuple(i*m+a for i,a in enumerate(x))
        P = set(combinations(chosen,2))
        rows.append((chosen,P))
    total = 0
    for y in product(range(b),repeat=m*k):
        color = [lists[v//m][index] for v,index in enumerate(y)]
        Q = {(u,v) for u,v in edges if v<m*k and color[u]!=color[v]}
        for chosen,P in rows:
            expected = {(i,j) for i,j in combinations(range(k),2)
                        if lists[i][y[chosen[i]]]==lists[j][y[chosen[j]]]}
            labels = {(u//m,v//m) for u,v in P-Q}
            assert labels and labels == expected
            total += 1
    return total


if __name__ == '__main__':
    print("Matching game", check_matchings())
    for lists in ([(0,1)]*3,[(1,0,1),(0,0,1),(1,1,0)],[(0,1,2)]*4):
        print('Projection',lists,check_projection(lists),'pairs passed')
