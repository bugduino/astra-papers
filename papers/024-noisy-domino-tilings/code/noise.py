"""Exact finite checks of noisy grids and the complete-graph comparison."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod

from verify import grid, eliminate, direct


def matchings(n):
    vertices, edges = grid(n)
    choices = [[] for _ in vertices]
    for i, (v, w) in enumerate(edges):
        choices[vertices.index(v)].append((i, vertices.index(w)))

    def visit(free, chosen):
        if not free:
            yield chosen
            return
        v = (free & -free).bit_length() - 1
        for bit, w in choices[v]:
            if free >> w & 1:
                yield from visit(free ^ (1 << v) ^ (1 << w), chosen | 1 << bit)
    return list(visit((1 << (n*n))-1, 0))


def triangle(n, clean):
    vertices, edges = grid(n)
    m = next(j for j in range(2, n+1) if 3*j*(j-1) >= len(edges))
    left = [i for i, (_, w) in enumerate(edges) if sum(w) < m]
    assert len(left) == m*(m-1) <= len(edges)//2
    border = [v for v in vertices if sum(v) == m-1]
    masks = [sum(1 << i for i in left if v in edges[i]) for v in border]
    counts = Counter(tuple(bool(x & mask) for mask in masks) for x in clean)
    assert all(sum(pattern) == m//2 for pattern in counts)
    assert len(counts) == comb(m, m//2)
    if n == 4:
        assert sorted(counts.values()) == [1, 1, 8, 8, 9, 9]
    print(f"n={n} tilings={len(clean)} m={m} diagonal counts={sorted(counts.values())}")


def evidence(n, size, tau, zero):
    vertices, edges = grid(n)
    black = [v for v in vertices if sum(v)%2 == 0]
    white = [v for v in vertices if v not in black]
    table = [((i+2)%5, (i+3)%7) if zero else (i+1, 2*i+3)
             for i in range(len(edges))]
    a = [(1-tau)*x+tau*y for x,y in table]
    b = [tau*x+(1-tau)*y for x,y in table]
    mat = [[0]*len(white) for _ in black]
    for i, (u,v) in enumerate(edges):
        if u not in black:
            u, v = v, u
        weight = b[i]*prod(a[j] for j,e in enumerate(edges) if u in e and i != j)
        sign = (-1)**u[0] if u[0] == v[0] else 1
        mat[black.index(u)][white.index(v)] = sign*weight
    det = abs(eliminate(mat)[0])
    # Compute the same weighted sum by recursion on vertices with no determinant.
    if all(a):
        expected = prod(a)*direct(n, [y/x for x,y in zip(a,b)])
    else:
        expected = sum(prod(b[i] if z >> i & 1 else a[i] for i in range(len(edges)))
                       for z in matchings(n))
    assert det/size == expected/size


def noisy(clean, dim, tau):
    return [sum(tau**d*(1-tau)**(dim-d) for d in ((x^z).bit_count() for x in clean))
            /len(clean) for z in range(1 << dim)]


def tiny_swap(clean):
    # First vertex on the 2 by 2 square has horizontal and vertical bits 0,1.
    for tau in [F(0), F(1,8), F(1,4), F(1,2)]:
        prob = noisy(clean, 4, tau)
        assert sum(prob) == 1
        def score(z, w):
            return ((z&1)-(w&1))*(((w>>1)&1)-((z>>1)&1))
        mean = F(0)
        for z, w in product(range(16), repeat=2):
            mean += prob[z]*prob[w]*score(z,w)
            mask = 2 | 4  # vertical edges in row-major grid order
            assert score(z,w) == -score((z & ~mask)|(w & mask), (w & ~mask)|(z & mask))
        assert mean == (1-2*tau)**2/2
        print(f"2x2 flip={tau} mean contrast={mean} support={sum(x>0 for x in prob)}")


def tree_test(l):
    edges = list(combinations(range(l), 2))
    dim = len(edges)
    trees = []
    for bits in combinations(range(dim), l-1):
        block = list(range(l))
        for i in bits:
            u,v = edges[i]
            block = [block[u] if x == block[v] else x for x in block]
        if len(set(block)) == 1:
            trees.append(sum(1 << i for i in bits))
    assert len(trees) == l**(l-2)
    tau = F(1,4)
    q = tau+(1-2*tau)*F(2,l)
    law = noisy(trees, dim, tau)
    def mass(h, p):
        return p**h*(1-p)**(dim-h)
    observed = sum((v-mass(i.bit_count(),q))**2/mass(i.bit_count(),tau)
                   for i,v in enumerate(law))
    b = (1-2*tau)**2/(tau*(1-tau))
    p = F(2,l)
    expected = F(0)
    for mask in range(1<<dim):
        d = mask.bit_count()
        incl = F(sum(x & mask == mask for x in trees),len(trees))
        assert incl <= p**d
        expected += b**d*(incl-p**d)**2
    assert observed == expected <= l*comb(l-1,2)*(b*p**2)**2*(1+b*p**2)**(dim-2)
    print(f"K_{l} trees={len(trees)} flip={tau} squared L2={observed}")


if __name__ == "__main__":
    for n in [2,4,6]:
        clean = matchings(n)
        triangle(n, clean)
        if n == 2:
            tiny_swap(clean)
        for tau, zero in product([F(0), F(1,8), F(1,2)],[False,True]):
            evidence(n,len(clean),tau,zero)
    for l in [3,4,5]:
        tree_test(l)
    print("All checks passed.")
