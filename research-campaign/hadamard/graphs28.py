"""OpenAI Codex — enumerate residual one-center ordinary graphs."""
from walk28 import sources,check,sharper,Counter,links,product

def graphs(vals, *, maximum_rank=None, symmetric_bound=False, group_bound=False, forced_rank=False):
    groups,bins=links(vals)
    n=len(groups)
    deg=[Counter(r) for i,r,z in groups]
    edges=[[] for _ in groups]
    labels=[(i,row) for i,row,z in groups]
    def rec(i):
        if i==n:
            yield edges
            return
        if not sum(deg[i].values()):
            yield from advance(i+1);return
        src=groups[i][0]
        def pick(j,pools,left):
            if left==0:
                yield ()
                return
            if j==len(pools):return
            a=pools[j]
            for k in range(min(len(a),left),-1,-1):
                for tail in pick(j+1,pools,left-k):
                    yield tuple(a[:k])+tail
        selections=[]
        for color,t in deg[i].items():
            if not t:continue
            pots={}
            for j in range(i+1,n):
                if groups[j][0]==color and deg[j][src]:
                    pots.setdefault((labels[j],tuple(edges[j])),[]).append(j)
            selections.append(list(pick(0,list(pots.values()),t)))
        for seq in product(*selections):
            for v in seq:
                for j in v:
                    deg[j][src]-=1;edges[j].append(i);edges[i].append(j)
            yield from advance(i+1)
            for v in seq:
                for j in v:
                    deg[j][src]+=1;edges[j].pop();edges[i].pop()
    pivots = {}

    if forced_rank and maximum_rank is not None:
        from forced_prefix import forced_bound
        group_bound = True
        colors = sorted({g[0] for g in groups})
        demands = tuple(tuple(d[c] for c in colors) for d in deg)

    if group_bound and maximum_rank is not None:
        symmetric_bound = True
        masks = []
        for color in range(len(vals)):
            mask = sum(1 << j for j,g in enumerate(groups) if g[0] == color)
            if not mask:
                continue
            masks.append(mask)
            # Image of this class indicator, known before any row is chosen.
            row = sum(1 << j for j,d in enumerate(deg) if d[color] % 2)
            while row:
                pivot = (row & -row).bit_length() - 1
                if pivot not in pivots:
                    pivots[pivot] = row
                    break
                row ^= pivots[pivot]
        if len(pivots) > maximum_rank:
            return

    def allowed(i):
        # With lowest-bit pivots the rank after restricting to the first
        # i columns is exactly the number of pivot positions below i.
        if symmetric_bound and 2*len(pivots) > maximum_rank:
            extra = sum(p >= i for p in pivots)
            if len(pivots) + extra > maximum_rank:
                if not group_bound:
                    return
                # Restrict tail rows to the class indicators as well.
                basis = {}
                for p,row in pivots.items():
                    if p < i:
                        continue
                    v = 0
                    for mask in masks:
                        v = (v << 1) | ((row & mask).bit_count() & 1)
                    while v:
                        k = v.bit_length()
                        if k not in basis:
                            basis[k] = v
                            break
                        v ^= basis[k]
                if len(pivots) + extra - len(basis) > maximum_rank:
                    return
        if forced_rank and i < n:
            prefix = tuple(sum(1 << j for j in row) for row in edges[:i])
            lower = forced_bound(prefix, masks, demands)
            if lower is None or lower > maximum_rank:
                return
        yield from rec(i)

    def rank_step(i):
        row = sum(1 << j for j in edges[i - 1])
        while row:
            pivot = ((row & -row) if symmetric_bound else row).bit_length() - 1
            if pivot not in pivots:
                if len(pivots) < maximum_rank:
                    pivots[pivot] = row
                    yield from allowed(i)
                    del pivots[pivot]
                return
            row ^= pivots[pivot]
        yield from allowed(i)

    advance = rec if maximum_rank is None else rank_step
    if forced_rank and maximum_rank is not None:
        yield from allowed(0)
    else:
        yield from rec(0)

def base(data):
    T,s,L=data
    H=[[23*(24*(i==j)-1)-(3+4*(i==22))*(3+4*(j==22)) for j in range(23)] for i in range(23)]
    def link(i,j):
        H[i][j]+=92;H[j][i]+=92
    v=15
    i=0
    for t,d,c,k in T:
        for _ in range(t):
            for j in range(k-c):
                link(i,v);v+=1
            if c:link(i,22)
            i+=1
    assert v==20+L[-2][-1]
    link(v,22 if v==21 else 21)
    return H

prime=1009
inv=[0]+[pow(i,-1,prime) for i in range(1,prime)]

def reduce(H,start,stop):
    for i in reversed(range(stop,start)):
        if not H[i][i]%prime:return False
        v=inv[H[i][i]%prime]
        row=H[i]
        for j in range(i):
            q=v*row[j]%prime
            if q:
                r=H[j]
                for k in range(j+1):
                    r[k]=(r[k]-q*row[k])%prime
    return True


def exact(H,edges):
    from math import isqrt
    from fractions import Fraction as Q
    A=[row[:] for row in H]
    for i,row in enumerate(edges):
        for j in row:A[i][j]+=92
    m=[[Q(x) for x in row] for row in A]
    for i in range(23):
        if m[i][i]<0:return False
        if m[i][i]==0:
            if any(m[i][i:]):return False
            break
        for j in range(i+1,23):
            q=m[j][i]/m[i][i]
            for k in range(i+1,23):m[j][k]-=q*m[i][k]
    else:return False
    R=[[(x+(3+4*(i==22))*(3+4*(j==22)))//23 for j,x in enumerate(row)] for i,row in enumerate(A)]
    from shape_four import solve
    _,det=solve(R,[0]*23)
    return isqrt(det)**2==det


def certify():
    from joint_four import passed
    from collision import profiles,coarse,projected,cross
    inputs=0
    for m,r,K,L,w in passed():
        if m==28:
            inputs+=1
            assert Counter(r)==Counter({(1,1):7,(3,1):15,(4,2):1})
            assert Counter(w)==Counter(r)
    assert inputs==33
    assert len(list(profiles()))==22
    assert sum(len(list(coarse(*p))) for p in profiles())==187
    assert len(list(projected()))==28 and len(list(cross()))==54
    assert len(list(sources()))==22
    assert sum(1 for a in sources() for v in check(a))==239
    assert sum(sharper(a,v) for a in sources() for v in check(a))==180
    total=pivots=0
    for i,a in enumerate(sources()):
        c=e=z=0
        H=base(a)
        A=[row[:] for row in H]
        assert reduce(A,23,15)
        B=[row[:j+1] for j,row in enumerate(A[:15])]
        for v in check(a):
            if not sharper(a,v):continue
            for graph in graphs(v):
                c+=1
                M=[row[:] for row in B]
                for j,row in enumerate(graph):
                    for k in row:
                        if j>k:M[j][k]+=92
                if reduce(M,15,0):continue
                e+=1
                if exact(H,graph):z+=1
        assert z==0
        total+=c
        pivots+=e
        print(i,c,e,z,flush=True)
    assert total==175455 and pivots==666
    print(total, "graphs,", pivots, "rational checks, zero survivors")

if __name__=='__main__':certify()
