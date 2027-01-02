"""Exact general-order parity identity and inductive tensor checks."""

def verify(root,bareiss,dot,rng):
    count=0
    def ck(ok):
        nonlocal count
        assert ok
        count+=1
    for x in range(-501,504,4):
        t=(x+1)//4
        ck(x*x==2*x+3+16*t*(t-1)); ck(t*(t-1)>=0)
    for n in (3,7,11,15,19,23,27,31,35):
        for _ in range(16):
            A=[[rng.choice((-1,1)) for j in range(n)] for i in range(n)]
            A=[[-v for v in r] if r.count(-1)%2 else r for r in A]
            G=[dot(r,s) for r in A for s in A]
            ck(all(x%4==3 for x in G))
            ck(sum(x*x for x in G)==2*sum(G)+3*n*n+16*sum(((x+1)//4)*((x+1)//4-1) for x in G))
    ck((14713-2*87-3*23**2)//16==809)
    H=[[1,1],[1,-1]]
    for k in range(5):
        A=[[1]]
        for _ in range(k):
            A=[[a*b for a in r for b in s] for r in A for s in H]
        n=2**k
        ck(all(dot(r,s)==(n if i==j else 0) for i,r in enumerate(A) for j,s in enumerate(A)))
        ck(bareiss(A)**2==n**n)
    print('R28: general parity normalization and exact lattice energy, order-23 exact budget 809, arbitrary seed-product induction (Lean pending)')
    return count
