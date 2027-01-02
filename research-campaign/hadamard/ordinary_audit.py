"""OpenAI Codex. Test ordinary extension against direct incidence subsets."""
from ordinary_row import extend,combinations
from random import Random

def run():
    yes=no=0
    rng=Random(29)
    exc=((-1,2),(-1,4),(-1,4),(1,0),(1,2))
    c=((-1,4),(-1,4),(-1,4),(1,2),(1,2))
    for trial in range(64):
        mask=rng.choice([i for i in range(32)if i.bit_count() in (2,3)])
        m=tuple(1 if mask>>j&1 else -1 for j in range(5))
        first=tuple(t*s for t,(s,d) in zip(m,c))
        n=13-first.count(1)
        z=first+(1,)*n+(-1,)*(18-n)
        N=tuple(i for i,(s,t)in enumerate(exc)if t and rng.randrange(4)==0)
        rows=[]
        for i,(s,d)in enumerate(exc):
            x=(23+4+3*s)//2
            y=(23+3+4+3*s+s*(4*(i in N)-1))//4
            selected=set(rng.sample([j for j,v in enumerate(z)if v>0],y)+
                         rng.sample([j for j,v in enumerate(z)if v<0],x-y))
            rows.append(tuple(1 if j in selected else -1 for j in range(23)))
        cols=tuple(sum(1<<i for i,row in enumerate(rows)if row[j]>0)for j in range(5,23))
        X=tuple(row[:5]for row in rows)
        if trial%2:
            N=(0,1,2,4)
            cols=tuple(sorted(cols))
        # Direct dot products use each original exceptional row.
        signs=tuple(tuple((2*(v>>i&1)-1)*s for v in cols)for i,(s,d)in enumerate(exc))
        rhs=tuple(4*(i in N)-1-sum(s*x*a for x,a in zip(X[i],first))+sum(signs[i])
                  for i,(s,d) in enumerate(exc))
        direct=any(all(2*sum(vec[k]for k in choice)==r for vec,r in zip(signs,rhs))
                   for choice in combinations(range(18),n))
        assert extend(exc,c,X,cols,mask,N)==direct
        yes+=direct
        no+=not direct
    assert yes and no
    print('PASS',yes,no)
if __name__=='__main__':run()
