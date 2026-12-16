"""OpenAI Codex. Apply isolate masks on the dual after eliminating two high vertices."""
from dual_pair27 import profiles,matrices,lists,key,label,solve,lcm,product,Counter
from walk_four import graphic
from isolate27 import isolates,cliques
from all_masks27 import candidates


def choices(D,L):
    G=[[4*L[i][j]-a*b+(24*a+(a==0))*(i==j)for j,b in enumerate(D)]for i,a in enumerate(D)]
    rhs=[a*(4*label(i)-1)for i,a in enumerate(D)]
    x,N=solve(G,rhs)
    scale=lcm(*(n for n in D if n))
    delta=scale*scale*N*(23*N-sum(a*b for a,b in zip(rhs,x)))
    options=[]
    for i,t in enumerate(D):
        if not t:continue
        sigma=sum(a*b for a,b in zip(L[i],x))
        group=[]
        for rows in lists(D,i,tuple(L[i])):
            norm=16*(t*sum(sum(x[j]for j in r)**2 for r in rows)-sigma*sigma)*(scale*scale//t)
            if i>3:assert t==1 and norm==0
            if norm<=36*delta:
                group.append((norm,[(i,tuple(sorted(r)),0)for r in rows]))
        options.append(group)
    for seq in product(*options):
        if 12*delta<=sum(a for a,_ in seq)<=36*delta:
            yield sum((g for _,g in seq),[])


def duals(D,C):
    assert D[4]+D[5]==1
    K=[(t,i,0,label(i),i) for i,t in enumerate(D)]
    r=(20+sum(i*label(i)*n for i,n in enumerate(D)))//2
    assert r in (3,4)
    for sig,L in matrices(D):
        for g in choices(D,L):
            C['norm']+=1
            if not graphic(K,g):continue
            C['simple']+=1
            a,opts=isolates(K,g,'match')
            if not opts:continue
            C['one']+=1
            if cliques(a,opts,r):
                C['multi']+=1
                if next(candidates(g,a,opts,r),None) is not None:
                    C['real']+=1
                    yield K,g


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--degree-four', action='store_true')
    group.add_argument('--degree-five-three-isolates', action='store_true')
    args = parser.parse_args()
    from marked_graphs27 import step
    keep=[]
    for D in reversed(profiles):
        if D[4]+D[5]!=1 or (args.degree_four and not D[4]):continue
        if args.degree_five_three_isolates and D != (3,1,6,12,0,1):continue
        C=Counter()
        surviving=list(duals(D,C))
        keep.append((D,surviving))
        signatures=Counter(key(K,g)for K,g in surviving)
        print(D,C,len(signatures),flush=True)
        if D[4]:
            assert C==(dict(norm=89,simple=59,one=34,multi=24) if D[0]==4 else
                       dict(norm=334,simple=334,one=119,multi=47))

        if D == (3,1,6,12,0,1):
            assert C == dict(norm=3142, simple=1994, one=1513, multi=838)
        if D == (2,2,7,11,0,1):
            assert C == dict(norm=6611, simple=6611, one=3442, multi=1651)
        assert not surviving

    for D,surviving in keep:
        r=(20+sum(i*label(i)*n for i,n in enumerate(D)))//2
        T=Counter()
        for K,g in surviving:
            a,opts=isolates(K,g,'match')
            for rows in candidates(g,a,opts,r):
                T['markings']+=1
                for E in step(rows,T):
                    if T['hits']<=2:print('example',D,E,flush=True)
        print('done',D,T,flush=True)
