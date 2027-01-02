"""OpenAI Codex. Direct energy, walk and edge-product oracle on four ordinary sites."""
from itertools import product,combinations
from random import Random
from slot_walk import allows

def run():
    assert __debug__
    rng=Random(134)
    yes=no=0
    t=(-1,-1,-1,1,1)
    for i in range(400):
        n=4
        isolated=0 if i%2==0 else None
        signs=tuple(rng.choice((-1,1))for _ in t)if isolated is not None else (0,)*5
        cols=tuple(sorted(rng.choices((3,6,7,14),k=n)))
        keys=sorted(set(cols))
        x=tuple(tuple(int(rng.randrange(6)==0)for _ in keys) for j in t)
        y=tuple(rng.randrange(-7,25)for _ in t)
        opts=[]
        for row in x:
            p=[tuple(combinations([j for j,m in enumerate(cols)if m==v],k))
               for v,k in zip(keys,row)]
            opts.append(tuple(sum(z,()) for z in product(*p)))
        actual=set()
        edges=list(combinations(range(n),2))
        for pick in product(*opts):
            values=[]
            budgets=[]
            for j,m in enumerate(cols):
                d=2*m.bit_count()-3
                b=[d,0] if isolated is None else [(d-1)//2,(d+1)//2]
                z=0
                for u,r in enumerate(pick):
                    if j in r:
                        b[int(signs[u]>0)]-=1
                        z+=t[u]
                values.append(1+3*d+4*z)
                budgets.append(b)
            if any(min(b)<0 for b in budgets):continue
            walks=tuple(sum(values[k]for k in r)for r in pick)
            cost=sum(a*b for a,b in zip(y,walks))
            energy=sum(a*a for a in values)
            for mask in range(64):
                calc=[[0,0] for _ in cols]
                v=cost
                for k,(a,b) in enumerate(edges):
                    if mask>>k&1:
                        calc[a][cols[b]&1 if isolated is not None else 0]+=1
                        calc[b][cols[a]&1 if isolated is not None else 0]+=1
                        v+=values[a]*values[b]
                if calc==budgets:
                    actual.add((energy,walks,v))
        for e,w,v in actual|{(0,(0,)*5,0)}:
            for k in (v,v+1):
                req=tuple(frozenset([a])for a in w)
                valid=allows(cols,isolated,signs,t,x,e,req,(k,y))
                assert valid==((e,w,k) in actual)
                yes+=valid
                no+=not valid
    assert yes and no
    print('PASS',yes,no)

if __name__=='__main__':run()
