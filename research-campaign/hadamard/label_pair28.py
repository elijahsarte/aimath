"""OpenAI Codex. Opposite profiles for the 28-edge coarse survivors."""
from degree_label28 import inputs,survivors,degree_bounds,Counter
from dual_four import dual_profiles
from shape_five import label_edge_test, known_degree_case
from moment_four import rowok,colok,spectra
from pathlib import Path
import json

FILE=Path(__file__).with_suffix('.json')

def export():
    result={}
    for i,(rows,K,budget,vs) in enumerate(inputs(28)):
        kept=[L for L in survivors(K,budget,Counter()) if degree_bounds(K,L)]
        if kept:
            result[str(i)]=dict(rows=rows,K=K,vs=vs,matrices=kept)
        print(i,len(kept),flush=True)
    assert {i:len(d['matrices'])for i,d in result.items()}=={'0':7,'11':35,'12':6,'13':220,'15':38}
    return json.dumps(result,separators=(',',':'))+'\n'

def cases():
    for i,obj in json.loads(FILE.read_text()).items():
        rows=tuple(map(tuple,obj['rows']))
        K=tuple(map(tuple,obj['K']))
        vs=tuple(map(tuple,obj['vs']))
        yield i,rows,K,vs,obj['matrices']

def candidates(rows,K,vs,L,stats):
    weighted=sum(n*K[i][3]*K[j][3] for i,row in enumerate(L) for j,n in enumerate(row))
    groups=[(t,d,w,u,d) for t,d,w,u in K]
    for v in vs:
        for col in dual_profiles(28,rows,v,weighted):
            stats['duals']+=1
            if known_degree_case(col) or not label_edge_test(rows,col):continue
            stats['open']+=1
            w=tuple(sorted((d,u) for u,d in col))
            if not colok(rows,w) or not rowok(groups,L,spectra(w)):continue
            stats['spectra']+=1
            yield w

def audit():
    for i,rows,K,vs,matrices in cases():
        stats=Counter()
        pool=Counter()
        for L in matrices:
            ps=list(candidates(rows,K,vs,L,stats))
            if ps:stats['matrices']+=1
            pool.update(ps)
        print(i,stats,len(pool),Counter(max(d for d,u in w) for w in pool),flush=True)

if __name__=='__main__':
    import sys
    if '--export' in sys.argv:
        output=export()
        with FILE.open('x')as f:f.write(output)
    elif '--regenerate' in sys.argv:
        assert FILE.read_text()==export()
    audit()
