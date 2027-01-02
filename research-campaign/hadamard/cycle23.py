"""Projection and component sums for a binary regular degree-two row Gram at order 23."""

N=23
def partitions(n,lo=3):
    if not n:
        yield ()
    for i in range(lo,n+1):
        for rest in partitions(n-i,i):
            yield (i,)+rest

def energy(parts,l):
    # For every Fourier order d dividing l, entire frequency d energy
    # in this component must land in columns of multiples of d.
    sectors={1:32-l}
    for d in range(2,l+1):
        if l%d: continue
        sectors[d]=24*d-sum(x for a,x in sectors.items() if d%a==0)-l
    assert sum(sectors.values())==23*l
    possible={}
    for d,val in sectors.items():
        mask=sum(1<<i for i,k in enumerate(parts) if k%d==0)
        possible[mask]=possible.get(mask,0)+val
    for m in range(1<<len(parts)):
        cost=sum(y for x,y in possible.items() if x&m==x)
        if cost>l*sum(z for i,z in enumerate(parts) if (m>>i)&1): return False
    return True

def sums(parts,l):
    # Column sums on a given row component. Constant on a column component.
    target=l*(32-l)
    dp={(0,0)}
    for k in parts:
        vals=[v for v in range(-l,l+1,2) if v*k%l==0 and (v*k//l-k)%2==0]
        dp={(a+k*v,b+k*v*v) for a,b in dp for v in vals if b+k*v*v<=target}
    return (3*l,target) in dp

def cyclic():
    # Fix two adjacent minus sites by rotation of minus sites.
    from itertools import combinations
    count=0
    for t in combinations(range(2,N),8):
        x=3+sum(1<<i for i in t)
        if all((x&((x>>d)|(x<<(N-d)))).bit_count()==4+(d==1)
               for d in range(1,12)):
            print('cyclic minus word',t)
            count+=1
    return count

def fifteen():
    from itertools import combinations,product
    parts=(3,5,15)
    good=[]
    for row in product(*(range(-k,k+1,2) for k in parts)):
        cols=[15*t//k for t,k in zip(row,parts)]
        if sum(row)==3 and sum(k*v*v for k,v in zip(parts,cols))==15*17:
            good.append(row)
    assert good==[(-1,1,3),(1,-1,3)]
    def correlations(k,mag):
        return {tuple(sum(word[j]*word[(j+d)%k] for j in range(k)) for d in range(1,8))
                for p in combinations(range(k),(k-mag)//2)
                for word in [[1-2*(i in p) for i in range(k)]]}
    A,B,C=[correlations(k,abs(x)) for k,x in zip(parts,good[0])]
    assert (len(A),len(B),len(C))==(1,2,160)
    for x,y in product(A,B):
        need=tuple(t-u-v for t,u,v in zip((3,-1,-1,-1,-1,-1,-1),x,y))
        assert need not in C
    print('15-row block correlations excluded',len(A)*len(B)*len(C))

if __name__=='__main__':
    P=list(partitions(N))
    E=[p for p in P if all(energy(p,l) for l in set(p))]
    S=[p for p in E if all(sums(p,l) for l in set(p))]
    assert len(P)==88 and E==S==[(3,5,15),(23,)]
    print(len(P),len(E),len(S),S)
    assert cyclic()==0
    fifteen()
