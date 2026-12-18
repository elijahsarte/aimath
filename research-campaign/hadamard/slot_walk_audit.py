"""OpenAI Codex. Direct labeled comparisons for the second walk."""
from itertools import product,combinations
from random import Random
from slot_walk import select,states,extras
from stub_joint import records

def run():
    assert __debug__
    rng=Random(3719)
    for i in range(500):
        a,b=rng.randrange(1,5),rng.randrange(1,5)
        # Each label occurs at most once per row, so no base-nine carry.
        lo,hi=(tuple((9**rng.randrange(4),rng.randrange(13))for _ in range(n))for n in (a,b))
        k,l=rng.randrange(a+1),rng.randrange(b+1)
        seen={}
        for L,H in product(combinations(lo,k),combinations(hi,l)):
            seen.setdefault(sum(x for x,y in L+H),set()).add(sum(y for x,y in L+H))
        x=rng.choice(list(seen))
        assert select(lo,hi,(k,l,*(x//9**j%9 for j in range(4))))==seen[x]
        assert not select(lo,hi,(k,l,8,8,8,8))
    valid=0
    for i in range(400):
        n=rng.randrange(1,5)
        b=rng.choice((1,3,5))
        signs=tuple(rng.choice((1,-1))for j in range(5)) if i%2 else (0,)*5
        t=(-1,-1,-1,1,1)
        x=tuple(rng.randint(0,min(2,n))for j in range(5))
        want=set()
        for targets in product(*(combinations(range(n),k)for k in x)):
            vals=[]
            good=True
            for u in range(n):
                neighbors=[j for j,r in enumerate(targets)if u in r]
                slots=[b,0] if not signs[0] else [b//2,1+b//2]
                for j in neighbors:slots[int(signs[j]>0)]-=1
                if min(slots)<0:
                    good=False
                    break
                vals.append((1+3*b+4*sum(t[j]for j in neighbors),*slots))
            if not good:continue
            sums=tuple(sum(vals[j][0]for j in subset)for subset in targets)
            want.add((sum(y*y for y,a,c in vals),tuple(sorted((a,c)for _,a,c in vals)),sums))
        got={(total,tuple(sorted(zip(neg,pos))),walk)for total,neg,pos,walk,y,masks in states(n,b,signs,t,x)}
        assert want==got
        valid+=bool(got)
    cnt=0
    for r,e in zip(records(),extras(),strict=True):
        assert r[-2:]==tuple(tuple(x for x,y in vals)for vals in e[-2:])
        cnt+=1
    assert cnt==20496
    print('PASS',500,400,valid,cnt)

if __name__=='__main__':run()
