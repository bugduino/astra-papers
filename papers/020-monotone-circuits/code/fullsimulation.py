"""Finite exact checks for the local identities in the deterministic simulation.

Small probabilities here exercise conditional laws and posterior identities.
They are not numerical tests of the asymptotic threshold or theorem.
"""
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as F
from itertools import product

N = 4
FULL = (1 << N) - 1
SETS = tuple(range(1 << N))
def subsets(x):
    return [s for s in SETS if not (s & ~x)]

@lru_cache(None)
def prob(x,p,u=FULL):
    if x & ~u: return F(0)
    return p**x.bit_count()*(1-p)**(u.bit_count()-x.bit_count())

def conditional_union_table(U, r, v, p):
    # Enumerate the three independent samples directly, integrating out the filler.
    filler=1-(1-r)/((1-v)*(1-p))
    assert 0<=filler<=1
    assert r!=1 or U==FULL
    table = {}
    for V,W in product(subsets(U), repeat=2):
        table[V,W] = prob(V,v)*prob(W,p)*filler**((U&~(V|W)).bit_count())*(1-filler)**(N-U.bit_count())/prob(U,r)
    assert sum(table.values())==1
    return table

def kernel_checks(r,v,p):
    result={}
    maxjoint=F(0)
    count=0
    for U in SETS:
        if not prob(U,r): continue
        table = conditional_union_table(U,r,v,p)
        Vmass=defaultdict(F)
        for (V,W),mass in table.items():Vmass[V]+=mass
        assert all(Vmass[V]==prob(V,v/r,U) for V in SETS)
        for S in subsets(U):
            accepted=defaultdict(F)
            for (V,W),mass in table.items():
                if W&S==0: accepted[V]+=mass
            Q=defaultdict(F)
            unions=defaultdict(F)
            margV=defaultdict(F)
            for (V,W),mass in table.items():
                new = mass*Vmass[V]/accepted[V] if not W&S else 0
                Q[W]+=new
                margV[V]+=new
                unions[(V|W)&~S]+=new
                assert new <= mass / (1-p*(1-v)/(r-v))**S.bit_count()
                if mass and S.bit_count()<=1:maxjoint=max(maxjoint,new/mass)
                count+=1
            assert sum(Q.values())==sum(unions.values())==1
            assert all(unions[T]==prob(T,(v+p-v*p)/r,U&~S) for T in SETS)
            assert all(Q[W]==prob(W,p/r,U&~S) for W in SETS)
            assert all(margV[V]==Vmass[V] for V in SETS)
            result[U,S]=Q
    print(f"Conditional union r={r}, v={v}, p={p}, checks={count}, max likelihood ratio for one suppressed cell={maxjoint}")
    return result

def nested_test():
    p=F(1,16); v1=F(1,2); t=F(1,2); r=v1*t; v2=F(1,8)
    Q1=kernel_checks(F(1),v1,p)
    Q2=kernel_checks(r,v2,p)
    best=F(0)
    bestpair=None
    for w1,w2 in product(SETS, repeat=2):
        # For this output pair optimize S_1 separately for EACH possible history.
        # The continuation probability depends on a history only via U_1.
        continuation = {U:max(Q2[U,S][w2] for S in subsets(U) if S.bit_count()<=1) for U in SETS}
        # V_1 is independent of W_1 for fixed S_0, since r_0=1.
        second=sum(prob(V1,v1)*sum(prob(U,t,V1)*continuation[U] for U in subsets(V1)) for V1 in SETS)
        first=max(Q1[FULL,S][w1] for S in SETS if S.bit_count()<=1)
        ratio=(first*second)/(prob(w1,p)*prob(w2,p))
        if ratio>best:best,bestpair=ratio,(w1,w2)
        assert ratio<=1/((1-p)*(1-p/r))
    print(f"Optimized adaptive pair likelihood over 256 possible outputs={best} at {bestpair}, bound={1/((1-p)*(1-p/r))}")
    # Deliberately invalid shortcut: bounding W_2 as product p after conditioning on U_1.
    wrong=Q2[FULL,0][FULL]/prob(FULL,p)
    assert wrong==256
    print(f"Conditional likelihood after disclosing U_1=full vs unconditional product p is {wrong}")

def posterior_test():
    # Two positions with two addresses each. Nonuniform row probabilities.
    pi={5:F(1,3),9:F(1,6),6:F(1,8),10:F(3,8)}
    assert sum(pi.values())==1
    def move(rho,B,j):
        new=defaultdict(F)
        for (a,D,b),mass in rho.items():
            U=D|B
            post=[(D2,c,m2*(1<<D2.bit_count())) for (_,D2,c),m2 in rho.items() if not (D2 & ~U)]
            den=sum(weight for _,_,weight in post)
            for D2,c,weight in post:
                if (D&D2).bit_count()<=j//2:
                    new[a,D&D2,c]+=mass*weight/den
        return new
    # Component masks are independent fair masks, with extension to density 7/8.
    pi2=defaultdict(F)
    J=defaultdict(lambda:defaultdict(F))
    for B1 in SETS:
        mid=move({(x,x,x):m for x,m in pi.items()},B1,4)
        for B2 in SETS:
            end=move(mid,B2,2)
            for extra in SETS:
                W=B1|B2|extra
                for (a,D,b),mass in end.items():
                    frag=b&~W
                    assert not (frag&~D) and not (D&~a) and frag.bit_count()<=1
                    J[W][a,frag,b]+=mass/(1<<(3*N))
    worst=F(0)
    arg=None
    pointwise_counter=None
    for W in SETS:
        cond=prob(W,F(7,8))
        r1=defaultdict(F);r2=defaultdict(F)
        for (a,frag,b),mass in J[W].items():
            r1[a]+=mass/cond
            r2[b]+=mass/cond
            pi2[b]+=mass
        assert all(r1[a]<=pi[a] for a in pi)
        for x in pi:
            if r2[x]>pi[x] and pointwise_counter is None:pointwise_counter=(W,x,r2[x],pi[x])
            if r2[x]/pi[x]>worst:worst=r2[x]/pi[x];arg=(W,x)
    assert all(pi2[b]<=pi[b] for b in pi)
    print(f"Two posterior rounds on 4096 component histories, total surviving mass={float(sum(pi2.values())):.9g}, max conditional second-tag ratio={float(worst):.9g} at {arg}")
    assert pointwise_counter==(1,9,F(906033,5290285),F(1,6))
    print(f"First violation of the stronger pointwise second-tag claim: {pointwise_counter}")

if __name__=="__main__":
    nested_test()
    posterior_test()
