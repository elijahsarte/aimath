"""OpenAI Codex. Refine leaves freely by their parents' neighbor patterns."""
from edge_projection28 import cases, project, sandwich, Counter
from pathlib import Path
from collections import defaultdict
import json


def patterns():
    profiles={i:(K,ms) for i,r,K,vs,ms in cases()}
    records=json.loads(Path(__file__).with_name('edge_projection28.json').read_text())
    for index,mat,rows in records:
        K,ms=profiles[index]
        G,rhs,x,N,delta=project(K,ms[mat])
        types=[i for i,(t,*_) in enumerate(K) for _ in range(t)]
        base=sum(x[i] for i in types)
        g=[(i,tuple(row),24*x[i]+4*sum(x[j] for j in row)-base-N*(4*K[i][3]-1))
                for i,row in zip(types,rows)]
        assert len(g)==23
        yield index,K,g,delta


def leaves(K,g):
    assert K[3][1]==1 and sum(t for t,d,w,u in K if d==1)==K[3][0]
    leaves=defaultdict(list)
    for i,row,f in g:
        if i==3:leaves[row[0]].append(f)
    ext=list(K)
    kinds={}
    out=[]
    for i,row,f in g:
        if i==3 and row!=(3,):continue
        if i==3 or 3 not in row:
            out.append((i,row,f))
            continue
        if (i,row) not in kinds:
            kinds[i,row]=len(ext)
            ext.append(K[3])  # only degree is used by sandwich
        leaf=kinds[i,row]
        out.append((i,tuple(leaf if j==3 else j for j in row),f))
        for _ in range(row.count(3)):
            out.append((leaf,(i,),leaves[i].pop()))
    assert len(out)==len(g)
    return ext,out


def live(counts):
    for idx,(index,K,g,delta) in enumerate(patterns()):
        stats=counts[index]
        stats['input']+=1
        ext,new=leaves(K,g)
        if sandwich(ext,new,delta,stats):
            stats['survive']+=1
            yield idx,K,g,delta


if __name__=='__main__':
    counts=defaultdict(Counter)
    kept=[idx for idx,*_ in live(counts)]
    print(counts)
