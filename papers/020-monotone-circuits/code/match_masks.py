"""Finite exact checks for the matching proof, using only the Python standard library."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations, product


def members(n):
    """All partial partitions into one- or two-element parts, encoded by bit sets."""
    def visit(unused):
        if not unused:
            yield frozenset()
            return
        v = unused & -unused
        rem = unused ^ v
        for tail in visit(rem):
            yield tail
            yield tail | {v}
        while rem:
            u = rem & -rem
            rem ^= u
            for tail in visit(unused ^ v ^ u):
                yield tail | {v | u}
    return tuple(visit((1 << n) - 1))


def check_decoder(n):
    """Test every actual marker assignment for every encoder/decoder candidate.

    No support is fixed. Any support containing z and a decoder alternative
    must reject that alternative as a strict improvement, or recover the
    exact same missed family D.
    """
    all_members = members(n)
    assert len(set(all_members)) == len(all_members)
    verts = tuple(1 << i for i in range(n))
    parts = {piece: [i for i in verts if piece & i] for m in all_members for piece in m}
    cases = admissible = strict = mixed = two_pairs = 0
    for z in all_members:
        free = [v for v in verts if not v & sum(z)]
        for Z in range(1 << n):
            D = frozenset(e for e in z if not e & Z)
            if not D:
                continue
            U = Z | sum(D)
            pairs = [e for e in D if e.bit_count() == 2]
            k = max(1, len(pairs))
            for nums in permutations(range(k), len(pairs)):
                numbers = dict(zip(pairs, nums))
                variable = free + [v for v in verts if any(e & v and e not in pairs for e in z)]
                for colors in product('ABC', repeat=len(free)):
                    for labels in product(range(k), repeat=len(variable)):
                        cases += 1
                        mixed += (0 < len(pairs) < len(D))
                        two_pairs += (len(pairs) == 2)
                        color = dict(zip(free, colors))
                        label = dict(zip(variable, labels))
                        for e in z:
                            for v in parts[e]:
                                color[v] = 'C' if e not in D else 'B' if e.bit_count()==1 else 'A'
                                if e in numbers:
                                    label[v] = numbers[e]

                        def legal(e):
                            if not e & U:
                                return False
                            vs = parts[e]
                            if len(vs) == 1:
                                return color[vs[0]] in 'BC'
                            a,b = vs
                            return (color[a] == color[b] == 'C' or
                                    (color[a] == color[b] == 'A' and e & U == e and label[a] == label[b]))

                        allowed = {e for e in parts if legal(e)}
                        assert z <= allowed
                        for alternative in all_members:
                            if alternative <= allowed:
                                admissible += 1
                                missed = frozenset(e for e in alternative if not e & Z)
                                assert missed <= D, (Z,z,alternative,missed,D)
                                if len(missed) < len(D):
                                    strict += 1
                                else:
                                    assert D <= alternative and U & ~sum(D) == Z
    print('decoder', dict(n=n, members=len(all_members), marker_cases=cases, mixed=mixed,
                          two_pairs=two_pairs, legal_alternatives=admissible, strict_improvements=strict))


def bernoulli(n, p):
    return [p**i.bit_count() * (1-p)**(n-i.bit_count()) for i in range(1 << n)]


def couple(n, block, p, q, data):
    """data[(W,D)] gives (probability, F). Assign block consecutive bits to each vertex."""
    w_probs = bernoulli(n,p)
    assert q * block <= p <= Q(1,2)
    assert all(sum(val[0] for (w,_),val in data.items() if w==i)==w_probs[i] for i in range(1<<n))
    for (w,_),(_,F) in data.items():
        assert all(not (w >> v & 1 and (F >> (v*block)) & ((1<<block)-1)) for v in range(n))
    product_block = bernoulli(block,q)
    state = {(wd,0):prob for wd,(prob,_) in data.items()}
    for v in range(n):
        offset = block*v
        bucket = defaultdict(list)
        for (wd,u), mass in state.items():
            bucket[u, wd[0] >> (v+1)].append((wd, mass, (data[wd][1] >> offset) & ((1<<block)-1)))
        new_state = {}
        for (u,suffix), rows in bucket.items():
            total = sum(row[1] for row in rows)
            good = sum(m for _,m,F in rows if not F)
            assert good >= p * total
            for candidate, mass0 in enumerate(product_block):
                used = sum(mass * mass0 / (1-q)**F.bit_count()
                           for _,mass,F in rows if F and not F & candidate)
                repair = (total*mass0 - used)/good
                assert 0 <= repair <= mass0/p
                for wd, mass, F in rows:
                    if F & candidate:
                        continue
                    transition = mass0/(1-q)**F.bit_count() if F else repair
                    assert 0 <= transition <= mass0/p
                    if transition:
                        new_state[wd, u | (candidate << offset)] = mass * transition
        state = new_state
        invariant = defaultdict(Q)
        conditional = defaultdict(Q)
        for (wd,u), mass in state.items():
            invariant[u,wd[0]>>(v+1)] += mass
            conditional[wd] += mass
        assert all(conditional[wd]==prob for wd,(prob,_) in data.items())
        assert invariant == {(prefix,suffix):a*b
                             for prefix,a in enumerate(bernoulli(offset+block,q))
                             for suffix,b in enumerate(bernoulli(n-v-1,p))}
    conditional_hit = defaultdict(Q)
    for (wd,u),mass in state.items():
        assert not u & data[wd][1]
        sub = u
        while sub:
            conditional_hit[wd,sub] += mass
            sub = (sub-1) & u
    assert all(mass <= data[wd][0]*(q/p)**sub.bit_count() for (wd,sub),mass in conditional_hit.items())
    return state


def check_coupling():
    # A triangle, oriented cyclically. Each vertex owns one edge.
    n = 3
    p, q = Q(1,2), Q(1,4)
    masks = [[F for F in range(1<<n) if not F & w] for w in range(1<<n)]
    tests = 0
    for forbidden in product(*masks):
        data = {(w,0):(Q(1,8), F) for w,F in enumerate(forbidden)}
        couple(n,1,p,q,data)
        tests += 1
    print('single-edge blocks, all deterministic forbidden maps', tests)
    # Three active vertices and two inactive vertices, with both incident
    # bipartite edges assigned to the active endpoint. D depends on W.
    p, q = Q(2,5), Q(1,5)
    for seed in range(16):
        data = {}
        for w, prob in enumerate(bernoulli(n,p)):
            chance = Q(1+((w*5+seed)%10),11)
            for d,weight in enumerate((chance,1-chance)):
                F = sum((((7*w + (seed+1)*(v+1) + 3*d + (w>>(v+1))) % 4) << (2*v))
                        for v in range(n) if not (w >> v & 1))
                data[w,d] = (prob*weight, F)
        couple(n,2,p,q,data)
    print('two-edge blocks, dependent auxiliary data', 16)
    # Demonstrate selection bias even though every conclusion of the lemma holds.
    n = 5
    p = q = Q(1,2)
    data = {(w,0):(Q(1,32),31 ^ w) for w in range(32)}
    state = couple(n,1,p,q,data)
    assert all(wd[0]==u for wd,u in state)
    event = sum(m for (wd,u),m in state.items() if wd[0]&7 == 0)
    hit = sum(m for (wd,u),m in state.items() if u)
    conditional_hit = sum(m for (wd,u),m in state.items() if wd[0]&7 == 0 and u) / event
    assert (event,hit,conditional_hit) == (Q(1,8),Q(31,32),Q(3,4))
    print('selection test P(event), P(row hit), P(row hit | event)',event,hit,conditional_hit)


if __name__ == '__main__':
    check_decoder(5)
    check_coupling()
