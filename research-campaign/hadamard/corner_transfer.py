"""OpenAI Codex. Simultaneous five-by-five adjacency equations."""
from paired_corner import both,rowgroups,subgraphs,Counter,stubs,pairs,lru_cache

N=5**5
powers=tuple(5**i for i in range(5))
bit=tuple(tuple(sum(1<<i for i in range(N) if i//p%5==v)for v in range(5))for p in powers)
codes=tuple(sum(p for i,p in enumerate(powers) if m>>i&1)for m in range(32))

@lru_cache(4096)
def pick(masks,flip):
    D=[1,0,0,0,0]
    for mask in masks:
        weight=codes[mask^flip]
        for k in range(4,0,-1):
            D[k]|=D[k-1]<<weight
    return D

def domains(axis,pins,edges):
    return tuple(pick(pins,31 if s==-1 else 0)[d-k] for (s,d),k in zip(axis,stubs(edges)))

def adjacent(e):
    return tuple(tuple(a+b-i for u,(a,b) in zip(e,pairs) if u and i in (a,b))for i in range(5))

@lru_cache(4096)
def shifts(exc,c,X,A,B):
    a=adjacent(A)
    b=adjacent(B)
    out=[]
    for i,(s,d) in enumerate(exc):
        vals=[]
        for j,(t,h) in enumerate(c):
            # q-p on the signed counts
            v=d-len(a[i])-h+len(b[j])+s-t
            v-=sum(s*exc[k][0]*t*X[k][j]for k in a[i])
            v+=sum(t*X[i][l]for l in b[j])
            assert v%2==0
            vals.append(v//2)
        out.append(tuple(vals))
    return tuple(out)

def feasible(R,C,S):
    def visit(r,c):
        if not r or not c:return True
        side,i,values=min(((u,j,m) for u,z in enumerate((r,c)) for j,m in z),
                          key=lambda x:x[2].bit_count())
        owned,other=(r,c) if not side else (c,r)
        left=tuple(pair for pair in owned if pair[0]!=i)
        while values:
            x=(values&-values).bit_length()-1
            values&=values-1
            reduced=[]
            for j,m in other:
                v=x//powers[j]%5+(S[j][i] if side else -S[i][j])
                if not (0<=v<5 and m&bit[i][v]):break
                reduced.append((j,m&bit[i][v]))
            else:
                if (visit(reduced,left) if side else visit(left,reduced)):return True
        return False
    return visit(list(enumerate(R)),list(enumerate(C)))

def run(profile):
    tests=set()
    for i,exc,ordinary,duals,labels,key in rowgroups():
        if i==profile:
            tests.update((exc,ordinary,d,e) for d in duals for e in subgraphs(labels,key))
    count=Counter()
    for exc,ordinary,d,A in sorted(tests):
        c,_=d
        before=count['kept']
        for X,cols,B,rows in both(exc,ordinary,d,A):
            R=domains(exc,rows,A)
            C=domains(c,cols,B)
            S=shifts(exc,c,X,A,B)
            count['cases']+=1
            if feasible(R,C,S):count['kept']+=1
            if count['cases']%50000==0:print(count,flush=True)
        count['nonempty']+=int(count['kept']>before)
    print('FINAL',profile,count)

if __name__=='__main__':
    import sys
    run(int(sys.argv[1]))
