"""OpenAI Codex. Project edge sums and differences onto type pairs."""
from walk_label28 import cases,walks,project,Counter
from shape_four import solve
from projected_pair28 import compute, filtered, candidates
from moment_four import spectra


def sandwich(K,g,delta,stats):
    # Use one representative per refined class.
    blocks=list(Counter(g).items())
    n=len(blocks)
    types=[i for (i,row,f),t in blocks]
    sizes=[t for _,t in blocks]
    rhs=[t*f for (i,row,f),t in blocks]
    stubs={}
    for k,((i,row,f),t) in enumerate(blocks):
        for j in row:stubs.setdefault((i,j),[0]*n)[k]+=t
    sharp=True
    for s in [1,-1]:
        # s=1 uses unsigned edges for a lower Gram bound, s=-1 differences for upper.
        M=[[(24-s*4*K[types[i]][1])*(i==j)*t-t*a
            for j,a in enumerate(sizes)] for i,t in enumerate(sizes)]
        den=1
        for (i,j),a in stubs.items():
            if i>j or (i==j and s==-1):continue
            h=sum(a)//(1+(i==j))
            vec=a if i==j else [x+s*y for x,y in zip(a,stubs[j,i])]
            if den%h:
                from math import gcd
                mult=h//gcd(h,den)
                den*=mult
                M=[[x*mult for x in row] for row in M]
            nz=[(k,v) for k,v in enumerate(vec) if v]
            for p,u in nz:
                for q,v in nz:M[p][q]+=s*4*(den//h)*u*v
        x,D=solve(M,rhs)
        gap=s*(den*sum(a*b for a,b in zip(x,rhs))-D*delta)
        if gap<0:return False
        loss=0
        for (i,j),a in stubs.items():
            if i>j or (i==j and s==-1):continue
            left=sorted(v for v,t in zip(x,a) for _ in range(t))
            right=sorted((v for v,t in zip(x,stubs[j,i]) for _ in range(t)),reverse=(s==1))
            e=[p+s*q for p,q in zip(left,right)]
            h=len(e)
            loss+=4*den*(h*sum(v*v for v in e)-sum(e)**2)//(h*(1+(i==j)))
        sharp &= ((5 if s==1 else 1)*gap*D>=den*loss)
    stats['sandwich']+=1
    if not sharp:return False
    return True


def audit():
    records=[]
    for i,r,K,vs,ms in cases():
        stats=Counter()
        for L in ms:
            delta=project(K,L)[-1]
            gs=[g for g in walks(K,L,stats) if sandwich(K,g,delta,stats)]
            stats['refined']+=len(gs)
            stats['matrices']+=bool(gs)
            if not gs:continue
            data,_=compute(K,L)
            ws=[spectra(w) for w in candidates(r,K,vs,L,stats) if filtered(w,data,delta)]
            count=0
            for g in gs:
                need=[((K[j][1],K[j][3]),sum(K[k][3] for k in row)) for j,row,f in g]
                if any(all(a in spec[key] for key,a in need) for spec in ws):
                    records.append((i,ms.index(L),[row for j,row,f in g]))
                    count+=1
            stats['dual']+=count
            stats['both']+=bool(count)
        print(i,stats,flush=True)

    assert Counter(i for i,_,_ in records)=={'13':171,'15':2}
    return records

if __name__=='__main__':
    import sys,json
    from pathlib import Path
    data=json.dumps(audit(),separators=(',',':'))+'\n'
    path=Path(__file__).with_suffix('.json')
    if '--export' in sys.argv:
        with path.open('x') as f:f.write(data)
    else:
        assert data==path.read_text()
