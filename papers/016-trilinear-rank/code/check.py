"""Exhaustive two-dimensional tests. Standard Python 3, no downloads."""
from itertools import product, permutations
from math import log2, isclose

basis = ((1, 0), (0, 1))
prices = ((1,1,1), (2,1,1), (1,2,1), (1,1,2), (3,1,2), (1,2,4))

def check(q):
    vectors = list(product(range(q), repeat=2))
    def rank(mat):
        a,b,c,d = mat
        return 2 if (a*d-b*c)%q else int(any(mat))
    def evaluate(T, p):
        return sum(t*p[0][i]*p[1][j]*p[2][k]
                   for t,(i,j,k) in zip(T,product(range(2),repeat=3))) % q
    def line(v):
        a,b = v
        return (1, b * pow(a, -1, q) % q) if a else (0,1)
    def cuts(T,i):
        j,k = [x for x in range(3) if x != i]
        p = [None]*3
        forms = set()
        for p[j], p[k] in product(vectors,repeat=2):
            f = tuple(evaluate(T,p) for p[i] in basis)
            if any(f):
                forms.add(line(f))
        # Supply bases for kernels of 0, 1 or 2 independent contractions.
        return ([(0,basis)] + [(1,((b,-a),)) for a,b in forms]
                + ([(2,())] if len(forms)>=2 else []))
    tight = set()
    for T in product(range(q), repeat=8):
        choices = [cuts(T,i) for i in range(3)]
        valid = [(m,n,k) for (m,A),(n,B),(k,C) in product(*choices)
                 if all(evaluate(T,p)==0 for p in product(A,B,C))]
        ranks = [rank([(u*T[i]+v*T[i+4])%q for i in range(4)]) for u,v in vectors]
        bias = sum(q**(-r) for r in ranks)/len(vectors)
        L = log2(q)
        for a,b,c in prices:
            s = min(a*m+b*n+c*k for m,n,k in valid)/a
            alpha = (b+c)/(2*a)
            for x in (0., .125, .5, .875, 1., 2**(-1/alpha)):
                Z = sum(x**(L*alpha*r) for r in ranks)/len(ranks)
                assert Z <= ((1+x)/2)**(L*s) + 1e-12
                for p in (1.5, 3.):
                    pp = p/(p-1)
                    g = ((1+x**p)/2)**(1/p)
                    h = ((1+x**pp)/2)**(1/pp)
                    assert Z <= ((g*h+x*(h/g)**((b-c)/(b+c)))/2)**(L*s/2)+1e-12
            assert isclose(Z,bias)
            if any(T) and (a,b,c)==(1,1,1) and abs(bias-.75**(L*s))<1e-12:
                tight.add(T)
        assert valid
    print(f'F_{q}: {q**8} tensors, {len(prices)} price triples, {len(tight)} nonzero unweighted equalities')
    # Independent enumeration of the two predicted binary orbits.
    predicted = set()
    if q == 2:
        for size in (1, 2):
            for U,V,W in product(permutations(vectors[1:],size),repeat=3):
                predicted.add(tuple(sum(u[i]*v[j]*w[k] for u,v,w in zip(U,V,W))%2
                                    for i,j,k in product(range(2),repeat=3)))
    assert tight == predicted

if __name__ == '__main__':
    check(2)
    check(3)
    for k in range(1,8):
        for d in range(1,7):
            for x in (.125,.5,.75):
                vals = [x**(k*sum(bits)/k) for bits in product(range(2),repeat=d)]
                assert abs(sum(vals)/len(vals) - ((1+x)/2)**d)<1e-12
    print('42 binary block profiles passed')
