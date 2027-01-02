"""OpenAI Codex. Centered tangents vs rational least squares on small graphs."""
from price_lower_audit import combinations,Q,Random,minimum

def compare():
    rng=Random(1423)
    count=positive=0
    for n in range(2,6):
        pairs=list(combinations(range(n),2))
        for bits in range(1,1<<len(pairs)):
            edges=[e for k,e in enumerate(pairs) if bits>>k&1]
            d=[sum(i in e for e in edges)for i in range(n)]
            if max(d)>3:continue
            def centered(z):
                dot=sum(x*y for x,y in zip(z,d))
                return [len(edges)*(z[i]+z[j])-dot for i,j in edges]
            q=[rng.randrange(-500,501)for _ in d]
            v=centered(q)
            optimum=minimum(edges,d,v)
            for scale in (5,200,1000):
                tangent=centered([x//2+rng.randrange(-scale,scale+1)for x in q])
                assert sum(tangent)==0
                row=sum(sum(x for x,e in zip(tangent,edges)if i in e)**2 for i in range(n))
                value=sum(8*a*b-4*b*b for a,b in zip(v,tangent))-Q(4096,3069)*row
                assert value<=optimum
                count+=1
                positive+=value>0
    print('PASS',count,positive)

if __name__=='__main__':
    assert __debug__
    compare()
