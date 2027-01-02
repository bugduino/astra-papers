"""Small reproducible checks. These do not build the asymptotic list."""
import numpy as np
from itertools import product, combinations
from math import log, exp, ceil
from fractions import Fraction as Q
rng = np.random.default_rng(2601)
def sub(a,invert=False,upper=False):
    a=list(map(int,a))
    for j in range(len(a).bit_length()-1):
        for i in range(len(a)):
            if (i>>j)&1 != upper: a[i] += (-1 if invert else 1)*a[i^(1<<j)]
    return a
def conv(x,y):
    # X_i=1+Z_i coordinates, then subset zeta and inverse at each degree pair
    n=len(x); s=[i.bit_count() for i in range(n)]
    def layers(a):
        u=sub(a,upper=True)
        return [sub([v*(s[i]==k) for i,v in enumerate(u)]) for k in range(n.bit_length())]
    p,q=layers(x),layers(y); w=[0]*n
    for i,r in enumerate(p):
        for j,t in enumerate(q):
            for k,c in enumerate(sub([a*b for a,b in zip(r,t)],True)):
                if c: assert 0<=i+j-s[k]<=min(i,j); w[k]+=c*(-2)**(i+j-s[k])
    return sub(w,True,True)
nr=0
for v in range(1,8):
    n=2**v
    for y in (product([-1,1],repeat=n) if v<=3 else rng.integers(-1,2,(10,n))):
        x=list(map(int,rng.integers(-101,102,n)))
        assert conv(x,y)==[sum(x[i^j]*int(a) for j,a in enumerate(y)) for i in range(n)]
        nr+=1
print('Exact signed XOR convolution cross-checks',nr)
cnt=0
for m,n in [(4,3),(5,3),(4,4)]:
    worst=0
    for a in product(range(2**m), repeat=n):
        d=min((x^y).bit_count() for x,y in combinations(a+(0,),2))
        assert 2*n*d<=m*(n+1)
        worst=max(worst,max(d-m//2,0)); cnt+=1
    print('Binary',m,n,'largest min retained support for coordinate/pair scalar tests',worst)
print('Binary tables checked',cnt)
cnt=0
for h,w in ((1,1),(3,5),(6,2),(4,4)):
    for b in (2,4,8):
        for j in range(100):
            def z(r,c):return rng.normal(size=(r,c))+1j*rng.normal(size=(r,c))
            X=[]; L=[]; P=[]
            H=10**rng.uniform(-4,4)
            for i in range(b):
                a=z(h,1)@z(1,w) if j%2 else z(h,w)
                if i and j%5==0: a=X[0]
                u,s,v=np.linalg.svd(a,full_matrices=False)
                s=np.minimum(H,s)
                X.append((u*s)@v)
                L.append((u*s)@u.conj().T)
                P.append((v.conj().T*s)@v)
            signs=([-1,1]*(b//2)) if j%5==0 else rng.choice([-1,1],size=b)
            Y=sum(x*t for x,t in zip(X,signs))
            lhs=np.sum(np.maximum(0,np.linalg.svd(Y,compute_uv=False)-H)**2)
            rhs=sum(np.trace(T[i]@T[k]).real for T in (L,P) for i,k in combinations(range(b),2))
            assert lhs<=rhs+1e-10*max(1,rhs)
            cnt+=1
print('Numerical complex block inequalities (incl. cancellation)',cnt)
assert Q(1,400)/(Q(99,100)-Q(1,2))**2<Q(1,64)
assert Q(13,16)**24<Q(1,64)
assert 2*Q(1,64)+Q(1,17)<Q(1,10)
assert Q(4,10)*Q(1,300)**2>Q(1,2**20)
assert (Q(1,2**10)-Q(1,2**44))>Q(1,2**11)
assert (Q(1,2**11)-2*Q(1,2**15)-Q(1,2**43))>Q(1,2**12)
assert (864*exp(-64**2/24))**.5<2**-40
assert 2**12/15>log(9) and 512>2*log(9)
for t in range(1,500):
    a=lambda i:ceil(Q(5,4)**i)
    assert a(t)-Q(sum(map(a,range(1,t))),2)<=Q(7,2)-Q(5,4)**t
print('Arithmetic margins passed incl. growth schedule through 499.')

# All signed pairs, including the global sign, as a small isotropic pool.
# This bypasses Walsh derandomization. It tests the two barriers in isolation.
from collections import Counter
from math import isqrt
def selection(m, inv):
    b = 2
    eta = 1/inv
    K = inv**2
    N = K*m
    rows = []
    for S in combinations(range(m), b):
        for signs in product([-1,1],repeat=b):
            r = np.zeros(m)
            r[list(S)] = signs
            rows.append(np.r_[r,abs(r)-b/m]/np.sqrt(b))
    V = np.array(rows)
    R = V[:,:m]
    w = len(V)//(2*m)
    assert 2*m*w == len(V)
    assert np.allclose(R.T@R,2*w*np.eye(m))
    assert np.linalg.eigvalsh(V.T@V)[-1] <= 2*w+1e-10
    A = np.zeros((2*m,2*m))
    counts = [Counter() for v in V]
    for j in range(N):
        u, l = 2*m*inv+j*(1+10*eta), -m*inv+j
        E = np.linalg.inv((u+1+10*eta)*np.eye(2*m)-A)
        D = np.linalg.inv(A[:m,:m]-(l+1)*np.eye(m))
        # Positive differences of traces via the resolvent identity.
        du = (1+10*eta)*np.trace(np.linalg.solve(u*np.eye(2*m)-A,E))
        dl = np.trace(np.linalg.solve(A[:m,:m]-l*np.eye(m),D))
        U = np.sum((V@(E@E/du+E))*V,axis=1)
        L = np.sum((R@(D@D/dl-D))*R,axis=1)
        i = int(np.argmax(L-U))
        assert L[i]-U[i] >= 4*eta/m-1e-10
        a = int((L[i]+U[i])*(m*inv)/2)
        assert U[i]<a/(m*inv)<L[i]
        counts[i][a]+=1
        A += (m*inv/a)*np.outer(V[i],V[i])
    assert np.linalg.eigvalsh(A/N)[-1] <= 1+12*eta+1e-9
    assert np.linalg.eigvalsh(A[:m,:m]/N)[0] >= 1-eta-1e-9
    # Reconstruct the grouped weights and round by exact integer comparisons.
    lam = [sum((Q(c*m*inv,a*N) for a,c in t.items()),Q(0)) for t in counts]
    assert sum(lam) <= (1+Q(12,inv))*m
    if m == 4:
        assert sum(lam) > 3  # replicating ceil(t) per update is too costly
    grid, used = 64*w*inv, 0
    rounded = np.zeros_like(A)
    for v,z in zip(V,lam):
        if not z: continue
        k = ceil(K*z)
        used += k
        target = 4*K*z*grid**2/k
        a = Q(isqrt(target.numerator//target.denominator),grid)
        weight = k*a*a/(4*K)
        assert 0<=a<=2 and 0<=z-weight<=Q(3,grid)
        rounded += float(weight)*np.outer(v,v)
    assert used <= 4*N
    assert np.linalg.eigvalsh(rounded)[-1] <= 1+12*eta+1e-9
    assert np.linalg.eigvalsh(rounded[:m,:m])[0] >= 1-2*eta-1e-9
    print('Grouped selection, dimension',m,'updates',N,'passed')
selection(4,256)
