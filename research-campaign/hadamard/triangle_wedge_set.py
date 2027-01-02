"""OpenAI Codex. Restrict repeated wedges by all subsets of center types."""
from triangle_project import inputs,options,contents,json,Q,allowance,solve,inverse,tests
from triangle_lists import combinations,Counter,comb,cache,four_lower

@cache
def deficits(a):
    # Each cell carries a wedge demand and a bit mask of eligible endpoint pairs.
    rows=[(0,0)]
    for count,mask in a:
        rows += [(b+count,m|mask) for b,m in rows]
    out=[0]*4
    for count,mask in rows:
        n=mask.bit_count()
        for j in range(4):out[j]=max(out[j],count-(j+1)*n)
    assert out[3]==0
    return sum(out)

def refined(K,types,row):
    h=len(K)
    masks=[[0]*h for _ in range(h)]
    counts={}
    for v,(t,r) in enumerate(zip(types,row,strict=True)):
        for c in r:masks[c][t]|=1<<v
        for i,j in combinations(sorted(r),2):
            pair=i,j
            if pair not in counts:counts[pair]=[0]*h
            counts[pair][t]+=1
    total=0
    for (i,j),d in counts.items():
        pairs=[]
        for c,w in enumerate(d):
            if not w:continue
            x,y=masks[c][i],masks[c][j]
            z=0
            while x:
                t=x&-x
                x-=t
                z|=(x if i==j else y)<<(23*(t.bit_length()-1))
            pairs.append((w,z))
        total+=deficits(tuple(pairs))
    f=(total+1)//2
    assert f>=four_lower(K,types,row)
    return f

def check(i):
    r,K,b,vs=list(inputs(30))[i]
    m=[x[0] for x in K]
    S=sum(n*d*d for n,d,*_ in K)
    types=[j for j,n in enumerate(m) for _ in range(n)]
    counts=Counter()
    for idx,L,rows in json.loads(contents(30)):
        if idx!=i or not tuple(options(r,K,vs,L,30)):continue
        U=[[24*m[j]*(j==k)+4*w for k,w in enumerate(a)] for j,a in enumerate(L)]
        q,s=solve(U,m)
        V,d=inverse(U)
        delta=Q(s-sum(x*y for x,y in zip(q,m)),s)
        for row in rows:
            assert len(row)==23 and all(len(a)==K[t][1] for t,a in zip(types,row))
            F=refined(K,types,row)
            assert F is not None
            cnt=allowance(S,F)
            e=[s-24*q[t]-4*sum(q[w] for w in a) for t,a in zip(types,row)]
            B=sum(x*x for x in e)
            g,bound,improve=tests(U,row,types,e)
            cost=sum(x*y*z for x,a in zip(g,V) for y,z in zip(g,a))
            assert cost>=0 and improve>=0
            P=(24*B+2*bound)*d
            counts['all']+=1
            for label,H in [('base',P),('local',P-2*improve*d),('project',P-cost),('both',P-cost-2*improve*d)]:
                assert H>=8*B*d
                top=delta-Q(B*B*d,s*s*H) if B else delta
                counts[label]+=int(min(delta-Q(B,38*s*s),top)<=cnt)
    print(i,counts,flush=True)
    assert counts['all']=={9:16540,14:3871}[i]
    return counts

if __name__=='__main__':
    assert __debug__
    for i in (9,14):check(i)
