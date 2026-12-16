"""OpenAI Codex — simultaneous dual isolates via exact class sums."""
from walk_four import passed,refine,graphic,Counter
from pair25 import cliques


def isolates(K,g,local=False):
    counts=Counter((i,r)for i,r,_ in g)
    groups=sorted(counts,key=counts.get,reverse=True)
    target=[9,4,20]+[t*((d-1-u)//2) for t,_,__,u,d in K]
    def encode(xs):return sum(x<<(7*i) for i,x in enumerate(xs))
    parts=[(1,{0:[()]}) for _ in range(2)]
    order=[[],[]]
    for i,r in groups:
        a=counts[i,r]
        w=encode([1,1+K[i][3],K[i][4]]+[r.count(j) for j in range(len(K))])
        side=min(range(2),key=lambda k:parts[k][0])
        order[side].append((i,r))
        n,s=parts[side]
        nxt={}
        for key,vs in s.items():
            for j in range(a+1):
                nxt.setdefault(key+j*w,[]).extend(v+((a,j),) for v in vs)
        parts[side]=n*(a+1),nxt
    (_,s),(_,t)=parts
    total=encode(target)
    opts=[]
    a=[]
    for key,vals in s.items():
        for p in vals:
            for q in t.get(total-key,()):
                a,z=zip(*(p+q))
                opts.append(z)
    if local and opts:
        opts=keep(K,order[0]+order[1],a,opts)
        if local=='match':
            from matching27 import symmetric
            opts=[z for z in opts if symmetric(K,order[0]+order[1],a,z)]
    return a,opts

def keep(K,groups,a,opts):
    # Necessary positive stubs at each type, with every source-type subset.
    cuts=[]
    for i,(_,_,_,u,d) in enumerate(K):
        h=(d-1-u)//2
        here=[(r,n)for (j,r),n in zip(groups,a) if i==j]
        types=sorted({k for r,n in here for k in r})
        # If there are zero positive slots, the aggregate equation already suffices.
        if not h:continue
        for mask in range(1,2**len(types)-1):
            J={k for l,k in enumerate(types) if mask>>l&1}
            cap=sum(n*min(h,sum(k in J for k in r))for r,n in here)
            weights=[(l,r.count(i))for l,(j,r) in enumerate(groups) if j in J and i in r]
            if cap < sum(a[l]*w for l,w in weights):
                cuts.append((cap,weights))
    return [z for z in opts if all(sum(z[l]*w for l,w in weights)<=cap for cap,weights in cuts)]

def sources():
    todo={}
    for m,r,K,L,w in passed():
        if m!=27:continue
        for y in [r,w]:
            assert sum(u for d,u in y)==-9 and all(u==(d%2)-1 for d,u in y)
        todo.setdefault(str((K,L)),(K,L,[]))[2].append(w)
    yield from todo.values()

def live(C,local=False):
    for K,L,ws in sources():
        for g in refine(K,L):
            C['start']+=1
            if not graphic(K,g):continue
            C['simple']+=1
            a,opts=isolates(K,g,local)
            if not opts:continue
            C['one']+=1
            others=[w for w in ws if cliques(a,opts,w.count((0,-1)))]
            if others:
                C['multi']+=1
                yield K,g,others

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('mode',choices=('basic','local','match'),default='local',nargs='?')
    mode=parser.parse_args().mode
    C=Counter()
    D=Counter()
    for K,g,ws in live(C,False if mode=="basic" else mode):
        for w in ws:D[w.count((0,-1)),max(w)[0]]+=1
    print(C,D)
    if mode=='basic':
        assert C==dict(start=23722,simple=14757,one=12158,multi=6026)
        assert D=={(2,5):5371,(3,4):1258,(3,5):655,(4,4):82}
    if mode=='local':
        assert C==dict(start=23722,simple=14757,one=4012,multi=785)
        assert D=={(2,5):385,(3,4):249,(3,5):400,(4,4):35}
    if mode=='match':
        assert C==dict(start=23722,simple=14757,one=3009,multi=753)
        assert D=={(2,5):380,(3,4):249,(3,5):373,(4,4):15}
