"""OpenAI Codex. Compare exact slot energies with all signed small completions."""
from slot_energy import allows,product,combinations
from random import Random

def run():
    rng=Random(97)
    yes=no=0
    t=(-1,-1,-1,1,1)
    for i in range(200):
        n=4
        isolated=0 if i%2==0 else None
        signs=tuple(rng.choice((-1,1))for _ in t)if isolated is not None else (0,)*5
        cols=tuple(sorted(rng.choices((3,6,7,14),k=n)))
        keys=sorted(set(cols))
        x=tuple(tuple(int(rng.randrange(5)==0)for _ in keys) for j in t)
        opts=[]
        for row in x:
            p=[tuple(combinations([j for j,m in enumerate(cols)if m==v],k))
               for v,k in zip(keys,row)]
            opts.append(tuple(sum(y,()) for y in product(*p)))
        actual=set()
        edges=list(combinations(range(n),2))
        for pick in product(*opts):
            target=0
            budgets=[]
            for j,m in enumerate(cols):
                d=2*m.bit_count()-3
                b=[d,0] if isolated is None else [(d-1)//2,(d+1)//2]
                z=0
                for u,r in enumerate(pick):
                    if j in r:
                        b[int(signs[u]>0)]-=1
                        z+=t[u]
                target+=(1+3*d+4*z)**2
                budgets.append(b)
            if any(min(b)<0 for b in budgets):continue
            for mask in range(64):
                calc=[[0,0] for _ in cols]
                for k,(a,b) in enumerate(edges):
                    if mask>>k&1:
                        calc[a][cols[b]&1 if isolated is not None else 0]+=1
                        calc[b][cols[a]&1 if isolated is not None else 0]+=1
                if calc==budgets:
                    actual.add(target)
                    break
        for target in actual|{target,target+8}:
            ok=allows(cols,isolated,signs,t,x,target)
            assert ok==(target in actual)
            yes+=ok
            no+=not ok
    assert yes and no
    print('PASS',yes,no)
if __name__=='__main__':run()
