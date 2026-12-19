"""OpenAI Codex. Combine shared endpoint bounds before interpolation."""
from inverse_clip_east import Q,S,FOCUS,OUT,keys,json,point,reprice,PAIRS,panel,BOT,V
from inverse_edge_zenith import NEW,FILE
from inverse_edge_452 import AUX
from inverse_edge_band32 import DATA,OUT as EARLY
from inverse_edge_half32 import HALF,MID

def best(p,s=S):
    q={k:p[k] for k in keys() if k in p}
    for f in (OUT,DATA,EARLY,AUX,MID):
        rows=[r for r in json.loads(f.read_text()) if tuple(map(Q,r[0])) in keys() or f==MID]
        for k,v in reprice(rows,s).items():
            q[k]=max(q.get(k,v),v)
    for f in (FOCUS,NEW,FILE):
        for h,r in json.loads(f.read_text()):
            k=tuple(map(Q,r[0]))
            if k in q:
                q[k]=max(q[k],point(r,s,Q(h)))
    assert set(keys())<=q.keys()
    return q

def blend(p,s=S):
    q=best(p,s)
    out={}
    for a,b in PAIRS:
        val=panel(q,a,b,BOT,V,s,n=8)
        if (a,HALF) in q and (b,HALF) in q:
            val=max(val,min(panel(q,a,b,u,v,s,n=8) for u,v in ((BOT,HALF),(HALF,V))))
        out[a,b,BOT,V]=val
    for k,v in sorted(q.items()):print(tuple(map(str,k)),float(v))
    print('combined',list(map(float,out.values())),flush=True)
    return out
