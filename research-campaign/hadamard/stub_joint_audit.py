"""OpenAI Codex. Compare filtered signed groups with direct counts."""
from stub_joint import signed_groups, powers, filters, records, both, domain, shifts, stubs
from isolated_corner import test
from random import Random
from itertools import product

def run():
    rng=Random(729)
    tests=0
    for i,e,o,duals,graphs,leaf,h,lo,hi in records():
        if not duals or i==9 and tests>=1000:continue
        ex=tuple(dict.fromkeys(e))
        for trial in range(500):
            base=tuple(rng.randrange(d+1)for s,d in e)
            q=tuple(rng.randrange(t+1)for t in base)
            expected=tuple(sum((v if g[0]>0 else t-v)for g,v,t in zip(e,q,base)if g==r)for r in ex)
            assert expected+(0,)*(4-len(ex))==signed_groups(e,base,sum(x*k for x,k in zip(powers,q)))
            tests+=1
        if tests in (500,1500):
            A=graphs[0]
            a=tuple(d-k for (_,d),k in zip(e,stubs(A)))
            for w in duals:
                tables=filters(e,o,w,A)
                if not tables:continue
                c=w[0]
                for X,cols,B,_ in both(e,o,w,A):
                    if not test(e,c,B,X,cols):continue
                    C=domain(e,c,B,X,cols)
                    S=shifts(e,c,X,A,B)
                    lookups=[]
                    for j in range(5):
                        z={}
                        for v in product(range(5),repeat=5):
                            p=sum(t*k for t,k in zip(v,powers))
                            if not C[j]>>p&1:continue
                            q=[x+y[j]for x,y in zip(v,S)]
                            if not all(0<=x<=y for x,y in zip(q,a)):continue
                            key=tuple(sum((v if g[0]>0 else t-v)for g,v,t in zip(e,q,a)if g==r)for r in ex)
                            key+=(0,)*(4-len(ex))
                            z[key]=z.get(key,0)|1<<p
                        lookups.append(z)
                    assert tuple(lookups) in tables[X,B]
                    break
                break
        if tests==2000:break
    assert tests==2000
    print('PASS',tests)

if __name__=='__main__':run()
