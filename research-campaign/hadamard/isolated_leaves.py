"""OpenAI Codex. Test isolated vertices with prescribed pendant counts."""
from corner_leaves import groups,mix
from corner_transfer import both,stubs,shifts,feasible,lru_cache,Counter
from isolated_filter import domain,test,transpose

@lru_cache(None)
def ok(exc,ordinary,dual,A,leaf):
    deg=tuple(d-k for (_,d),k in zip(exc,stubs(A)))
    c,_=dual
    for X,cols,B,rows in both(exc,ordinary,dual,A):
        if not test(exc,c,B,X,cols):continue
        Y=transpose(exc,c,X)
        if not test(c,exc,A,Y,rows):continue
        if any(t and Y[j][i]<0 for i,t in enumerate(leaf)for j,(_,h)in enumerate(c)if h==0):continue
        R=tuple(mix(rows,31 if s==-1 else 0,d,t)for (s,_),d,t in zip(exc,deg,leaf))
        C=domain(exc,c,B,X,cols)
        if feasible(R,C,shifts(exc,c,X,A,B)):return True
    return False

def run():
    counts=Counter()
    for i,exc,o,dual,graphs,leaf,labels,row in groups():
        counts[i,'before']+=bool(dual)
        counts[i,'after']+=any(ok(exc,o,w,A,leaf)for w in dual for A in graphs)
    print(counts)

if __name__=='__main__':run()
