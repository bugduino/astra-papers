"""Finite reproduction tests of the exact Boolean Chow construction, Python >=3.9."""
from fractions import Fraction
from itertools import product
from math import lcm


def cost(h):
    return (h-1)*(h.bit_length()-1)+4


def select_blocks(N):
    spare = N-4
    blocks = []
    while spare >= 10:
        h = 4
        while cost(2*h) <= spare:
            h *= 2
        blocks.append(h)
        spare -= cost(h)
    return blocks


def capacity(N):
    blocks = select_blocks(N)
    m = blocks[0]
    k = sum(blocks)
    l = len(blocks)
    r = k-l
    s = N-2*k-2*l
    L = sum((h-1)*(h.bit_length()-3) for h in blocks)-(m.bit_length()-3)
    assert 4 <= N-sum(map(cost,blocks)) < 14
    assert all(blocks.count(h)<=2 for h in blocks)
    assert k < 4*m and L+(r-1).bit_length()<=s<=L+11+(m.bit_length()-1)
    return blocks, k, l, r, s, L


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def solve_left_sign(A):
    """Solve A w = 1 exactly and scale up to integer entries."""
    n = len(A)
    mat = [list(map(Fraction,row))+[Fraction(1)] for row in A]
    for j in range(n):
        i = next(i for i in range(j,n) if mat[i][j])
        mat[i],mat[j] = mat[j],mat[i]
        p = mat[j][j]
        mat[j] = [v/p for v in mat[j]]
        for i in range(n):
            if i!=j and mat[i][j]:
                p = mat[i][j]
                mat[i] = [a-p*b for a,b in zip(mat[i],mat[j])]
    den = lcm(*(row[-1].denominator for row in mat))
    w = [int(row[-1]*den) for row in mat]
    assert all(dot(row,w) == den for row in A)
    return w


def build(N, full=False):
    blocks,k,l,r,s,L = capacity(N)
    n = N-s+1
    B = [[0]*(n-1) for _ in range(n-1)]
    for i in range(k+r):
        B[i][i] = 1
    x = y = 0
    q = []
    for t,h in enumerate(blocks):
        v = k+r+3*t
        for i in range(h):
            B[x+i][v] = 1
            for j in range(1,h):
                B[x+i][k+y+j-1] = int((i&j).bit_count()%2==0)
        for j in range(h-1):
            q.append(q[-1]*(h//4) if q else 1)
            B[v+1][k+y+j] = 1
        for i,j in product(range(3),repeat=2):
            B[v+i][v+j] = int(i!=j)
        x += h
        y += h-1
    for i in range(r-1):
        for j in range(k):
            B[k+i][j] = B[j][k+i+1]
    assert q[-1] == (1<<L)
    # Compute remaining coordinates directly from column equations.
    a = [-sum(q[j]*B[k+j][i] for j in range(r)) for i in range(k)]
    z = []
    for t in range(l):
        u = sum(a[i]*B[i][k+r+3*t] for i in range(k))
        assert u%2==0
        z.extend([u//2, -u//2, -u//2])
    w = a+q+z
    assert sum(w)==1
    assert [dot(w,col) for col in zip(*B)] == [int(i==k) for i in range(n-1)]
    A = [[1]*n]+[[1]+[1-2*v for v in row] for row in B]
    raw = [sum(w)]+[-v for v in w]
    A = [[x if v>=0 else -x for x in row] for v,row in zip(raw,A)]
    counts = list(map(abs,raw))
    assert max(counts)<=1<<s
    assert [dot(counts,col) for col in zip(*A)] == [2*int(i==k+1) for i in range(n)]
    folded = [(tuple(row[0]*t for t in row[1:]),row[0],count)
              for row,count in zip(A,counts)]
    assert len({x for x,_,_ in folded}) == n
    assert sum(sign*v for _,sign,v in folded) == 0
    if s <= 16:
        labels = [0]*(1<<s)
        offsets = {1:0,-1:0}
        flips = set()
        for x,sign,count in folded:
            for j in range(count):
                label = (offsets[sign]+j)%(1<<s)
                labels[label] += sign
                assert (x,label) not in flips
                flips.add((x,label))
            offsets[sign] += count
        assert labels == [0]*(1<<s)
    if full:
        w = solve_left_sign(A)
        moments = [0]*(N+1)
        l1 = 0
        for x in product((-1,1), repeat=N):
            z = (1,)+x
            f = 1 if dot(z[:n],w)>=0 else -1
            label = sum(1<<j for j,v in enumerate(x[n-1:]) if v>0)
            g = -f if (x[:n-1],label) in flips else f
            l1 += abs(f-g)
            moments = [m+(f-g)*u for m,u in zip(moments,z)]
        assert moments == [4*int(i==k+1) for i in range(N+1)]
        assert l1 == 2*sum(counts)
    if full or N in (29,54,104,200,500):
        print(f'N={N}, blocks={blocks}, s={s}, flips={sum(counts)}, raw Chow component {k+1} (zero based) = 4, full={full}')


if __name__ == '__main__':
    for N in range(14,100001):
        capacity(N)
    print('Passed all slot and capacity tests for N=14..100000.')
    for N in list(range(14,201))+[256,384,500,700,1024]:
        build(N,full=N<=16)
    print('Passed exact matrix, incidence and truth-table checks.')
