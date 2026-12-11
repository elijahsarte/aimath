"""R15 read-only constructive coverage and explicit witness replay."""
from itertools import combinations
from pathlib import Path
import json
from overfull_checks import verify_coloring
ROOT=Path(__file__).resolve().parent

def require(ok,msg):
    if not ok: raise RuntimeError(msg)

def edges_of(n,m):
    return [e for i,e in enumerate(combinations(range(n),2)) if m>>i&1]

def reps():
    a=json.loads((ROOT/'results/atlas_candidates_0_7.json').read_text())
    require(set(a)==set(map(str,range(8))),'Atlas orders')
    return [a[str(n)] for n in range(8)]+[json.loads((ROOT/'results/order8_candidates.json').read_text())]

def run(path=None):
    cs=reps(); cert=json.loads((path or ROOT/'results/extension_certificate_R15.json').read_text())
    require(set(cert)=={'schema','extensions','classification'} and cert['schema']==1,'Schema')
    require(len(cert['extensions'])==8 and len(cert['classification'])==9 and cs[0]==[0],'Coverage base')
    rows=[]
    for n,ms in enumerate(cs):
        pairs=list(combinations(range(n),2))
        require(all(type(m) is int and 0<=m<1<<len(pairs) for m in ms) and len(set(ms))==len(ms),'Masks')
        r=dict(n=n,representatives=len(ms),extension_maps=0,edge_transport_checks=0,eligible=0,colorings=0,overfull=0,ineligible=0,minimal_pair_bounds=0)
        if n:
            parents=[edges_of(n-1,m) for m in cs[n-1]]; width=1<<(n-1); records=cert['extensions'][n-1]
            require(len(records)==len(parents)*width,'Missing extensions')
            bits={e:1<<i for i,e in enumerate(pairs)}; bits.update({(v,u):b for (u,v),b in list(bits.items())})
            for i,(j,p) in enumerate(records):
                require(type(j) is int and 0<=j<len(ms),'Target index')
                require(isinstance(p,str) and len(p)==n and set(p)==set(map(str,range(n))),'Not a permutation')
                p=list(map(int,p)); base,s=divmod(i,width)
                child=parents[base]+[(v,n-1) for v in range(n-1) if s>>v&1]
                require(sum(bits[p[u],p[v]] for u,v in child)==ms[j],f'Edge transport n={n}, i={i}')
                r['extension_maps']+=1; r['edge_transport_checks']+=len(child)
        entries=cert['classification'][n]; require(len(entries)==len(ms),'Missing classifications')
        for m,(k,tag,w) in zip(ms,entries,strict=True):
            es=edges_of(n,m); deg=[0]*n
            for u,v in es: deg[u]+=1; deg[v]+=1
            require(type(k) is int and k==max(deg,default=0),'Degree')
            if 3*k<=n:
                require(tag=='I' and w is None,'Eligibility'); r['ineligible']+=1; continue
            r['eligible']+=1
            if tag=='C':
                require(isinstance(w,list) and all(type(c) is int for c in w) and verify_coloring(n,es,k,w),'Color witness'); r['colorings']+=1
            elif tag=='O':
                require(type(w) is int and 0<w<1<<n,'Subset mask')
                internal=lambda s:sum(bool(s>>u&1 and s>>v&1) for u,v in es)
                excess=internal(w)-k*(w.bit_count()//2)
                require(excess>0 and w.bit_count()%2==1 and w.bit_count()>k,'Overfull witness')
                s=(w-1)&w
                while s:
                    require(internal(s)<=k*(s.bit_count()//2),'Nonminimal witness'); s=(s-1)&w
                for u,v in combinations([v for v in range(n) if w>>v&1],2):
                    require(internal(w)-internal(w & ~(1<<u) & ~(1<<v))>=k+excess,'Minimal pair inequality'); r['minimal_pair_bounds']+=1
                r['overfull']+=1
            else: raise RuntimeError('Unknown witness tag')
        require(r['eligible']==r['colorings']+r['overfull'] and r['representatives']==r['eligible']+r['ineligible'],'Classification count')
        rows.append(r); print('[EXTENSION CERT] '+json.dumps(r),flush=True)
    return rows

if __name__=='__main__': run()
