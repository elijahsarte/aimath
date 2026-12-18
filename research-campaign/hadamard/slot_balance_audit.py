"""OpenAI Codex. Random labeled graph oracle for the energy-walk balance."""
from random import Random
from slot_balance import masses,feasible

def run():
    assert __debug__
    rng=Random(529)
    exc=((-1,2),(-1,2),(-1,4),(1,0),(1,4))
    groups=tuple(dict.fromkeys(exc))
    base=(2,2,3,0,3)
    for trial in range(1000):
        t=tuple(rng.choice((-1,1))for _ in range(5))
        c=tuple((s,4)for s in t)
        masks=[rng.choice((3,5,7,14,15,31))for _ in range(18)]
        d=[2*m.bit_count()-3 for m in masks]
        adj=[set(rng.sample(range(5),rng.randrange(1+min(k,5))))for k in d]
        r=tuple(sum(j in z for z in adj)for j in range(5))
        D=[[rng.randrange(b+1)for _ in range(5)]for b in base]
        W=tuple((0,0)+tuple(sum(row[j]for x,row in zip(exc,D)if x==g)for g in groups)for j in range(5))
        S=tuple(tuple((D[i][j]if s>0 else base[i]-D[i][j])-
                      sum(j in z and bool(m>>i&1)==(u>0)for z,m in zip(adj,masks))
                      for j,u in enumerate(t))for i,(s,b)in enumerate(exc))
        mass=masses(exc,base,S,c,r,W)
        raw=[1+3*k for k in d]
        y=[a+4*sum(t[i]for i in z)for a,z in zip(raw,adj)]
        def sums(v):return tuple(sum(a for a,z in zip(v,adj)if j in z)for j in range(5))
        assert mass==sums(raw)
        req=tuple(frozenset([a])for a in sums(y))
        energy=sum(a*a for a in y)
        origin=sum(a*a for a in raw)
        assert feasible(t,r,origin,mass,req,energy)
        assert not feasible(t,r,origin,mass,req,energy+16)
    print('PASS',1000,1000,1000)

if __name__=='__main__':run()
