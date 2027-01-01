"""Small exact cross-checks. Python 3.9+, standard library only."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, comb
from pathlib import Path


def grid(n):
    v = [(x,y) for y in range(n) for x in range(n)]
    e = [(a,b) for a in v for b in ((a[0]+1,a[1]),(a[0],a[1]+1)) if b in v]
    return v, e


def direct(n, weights):
    v, e = grid(n)
    rows = [[] for _ in v]
    for (a,b), w in zip(e, weights):
        rows[v.index(a)].append((1 << v.index(b), w))

    @lru_cache(None)
    def count(free):
        if not free:
            return 1
        i = (free & -free).bit_length() - 1
        return sum(w * count(free ^ (1 << i) ^ j)
                   for j,w in rows[i] if j & free and w)
    return count((1 << (n*n))-1)


def edge(a,b):
    return tuple(sorted((a,b)))


def cells(p):
    for u in range(1-p,p,2):
        for v in range(1-p,p,2):
            corners = [(u+v+i,u-v+j) for i,j in [(-1,-1),(1,-1),(1,1),(-1,1)]]
            yield [edge(a,b) for a,b in zip(corners,corners[1:]+corners[:1])]


def diamond_face(n, weights):
    # Store only (lowest t-exponent, positive leading coefficient).
    def mul(a,b):
        return a[0]+b[0], a[1]*b[1]

    def add(a,b):
        if a[0] == b[0]:
            return a[0], a[1]+b[1]
        return min(a,b)

    def convert(a):
        return tuple(2*z+1-n for z in a)

    square = {edge(convert(a),convert(b)): F(w) for (a,b),w in zip(grid(n)[1],weights)}
    data = {}
    for cell in cells(n):
        for e in cell:
            (x,y),(u,v) = e
            assert e not in data
            cap = (y == v and abs(y)>n) or (x == u and abs(x)>n)
            data[e] = int(e not in square and not cap), square.get(e,F(1))
    output = 0,F(1)
    for p in range(n,0,-1):
        assert len(data) == 4*p*p
        new = {}
        for cell in cells(p):
            a,b,c,d = [data[e] for e in cell]
            delta = add(mul(a,c),mul(b,d))
            output = mul(output,delta)
            for e, opposite in zip(cell,[c,d,a,b]):
                if all(abs(x)+abs(y) <= 2*(p-1) for x,y in e):
                    new[e] = opposite[0]-delta[0], opposite[1]/delta[1]
        data = new
    assert output[0] == 0 and output[1].denominator == 1
    return int(output[1])


def eliminate(a, inverse=False):
    """Fraction elimination, returning determinant and optionally inverse."""
    n = len(a)
    mat = [list(map(F,row))+([F(i == j) for j in range(n)] if inverse else [])
           for i,row in enumerate(a)]
    det = F(1)
    for j in range(n):
        i = next((i for i in range(j,n) if mat[i][j]),None)
        if i is None:
            assert not inverse
            return F(0),None
        if i != j:
            mat[i],mat[j] = mat[j],mat[i]
            det = -det
        p = mat[j][j]
        det *= p
        mat[j] = [x/p for x in mat[j]]
        for k in range(0 if inverse else j+1,n):
            if k != j and mat[k][j]:
                q = mat[k][j]
                mat[k] = [x-q*y for x,y in zip(mat[k],mat[j])]
    return det,[row[n:] for row in mat] if inverse else None


def check_signs(n,z):
    # Real signing gauge-equivalent to horizontal 1 and vertical i.
    v, e = grid(n)
    black = [a for a in v if sum(a)%2 == 0]
    white = [a for a in v if sum(a)%2]
    k = [[0]*len(white) for _ in black]
    locations = []
    for a,b in e:
        if sum(a)%2:
            a,b = b,a
        i,j = black.index(a),white.index(b)
        s = 1 if a[1] == b[1] else (-1)**a[0]
        k[i][j] = s
        locations.append((i,j,s))
    det, inv = eliminate(k,True)
    assert abs(det) == z
    p = [s*inv[j][i] for i,j,s in locations]
    assert min(p) >= F(1,36)
    decay = max(abs(inv[j][i])*max(abs(a[0]-b[0]),abs(a[1]-b[1]))
                for i,a in enumerate(black) for j,b in enumerate(white))
    assert decay <= 8
    for t in range(len(e)):
        assert z*(1-p[t]) == direct(n,[int(r != t) for r in range(len(e))])
    seam = [r for r,(a,b) in enumerate(e) if a[1]+1 == n//2 == b[1]]
    def avoids(indices):
        sub = [locations[t] for t in indices]
        m = [[(i == j)-inv[w][b]*s for j,(b,_,s) in enumerate(sub)]
             for i,(_,w,_) in enumerate(sub)]
        prob = eliminate(m)[0]
        assert prob*z == direct(n,[int(r not in indices) for r in range(len(e))])
        return prob
    for t in range(len(e)):
        avoids([t,(t+1)%len(e)])
    prob = avoids(seam)
    naive = F(1)
    for t in seam:
        naive *= 1-p[t]
    return min(p),decay,prob,naive


def rectangle(n,m):
    # Absolute determinant of H_n (x) I_m + i I_n (x) H_m is Z^2.
    # After diagonalizing H_m, tridiagonal expansion gives C_r=H_m C_(r-1)+C_(r-2).
    previous = [[0]*m for _ in range(m)]
    current = [[int(i==j) for j in range(m)] for i in range(m)]
    zero = [0]*m
    for _ in range(n):
        padded = [zero]+current+[zero]
        previous,current = current,[[x+y+z for x,y,z in zip(padded[i],padded[i+2],previous[i])]
                                    for i in range(m)]
    # Fraction-free Bareiss elimination, positive definite for even n.
    den = 1
    for i in range(m-1):
        pivot = current[i][i]
        assert pivot > 0
        for j in range(i+1,m):
            for k in range(i+1,m):
                num = current[j][k]*pivot-current[j][i]*current[i][k]
                current[j][k],rem = divmod(num,den)
                assert rem == 0
        den = pivot
    result = isqrt(current[-1][-1])
    assert result*result == current[-1][-1]
    return result


def cuts_check():
    counts = 0
    v,e = grid(4)
    for line in Path('cuts.txt').read_text().splitlines()[2:]:
        k,number,peak,num_winners,a,s = (int(z,0) for z in line.split())
        assert number == comb(24,k)//(1+(k==12))
        counts += number
        assert bin(a).count('1') == k and num_winners > 0
        permitted = [int(((a>>r)&1) == ((s>>v.index(u))&1) == ((s>>v.index(w))&1))
                     for r,(u,w) in enumerate(e)]
        assert direct(4,permitted) == peak
    print('Balanced 4x4 cuts modulo swap, all five extremizers rechecked:',counts)


if __name__ == '__main__':
    cuts_check()
    assert F(35,36)**2 + F(256,126**2) < F(63,64)**2
    print('n Z weighted_Z min_edge max(distance*abs(inverse)) seam_absent independent_guess')
    for n in (2,4,6,8):
        ones = [1]*len(grid(n)[1])
        weights = [1+(7*t*t+3*t+5*n)%17 for t in range(len(ones))]
        z = direct(n,ones)
        zw = direct(n,weights)
        assert diamond_face(n,ones) == z == rectangle(n,n)
        assert diamond_face(n,weights) == zw
        low,decay,seam,guess = check_signs(n,z)
        assert seam*z == rectangle(n,n//2)**2
        print(n,z,zw,low,decay,seam,guess)
    print('No crossing of a middle seam. Each interval is a certified decimal enclosure.')
    for n in (2,4,6,8,12,16,24,32,48,64,96):
        prob = F(rectangle(n,n//2)**2,rectangle(n,n))
        power = 0
        while prob*10**power < 1:
            power += 1
        k = int(prob*10**(power+6))
        assert F(k,10**(power+6)) <= prob < F(k+1,10**(power+6))
        print(f'n={n:2d} [{k},{k+1}) * 10^(-{power+6})')
    print('All checks passed.')
