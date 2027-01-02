"""OpenAI Codex. Force degree splits on the entire opposite graph."""
from corner_transfer import both,rowgroups,subgraphs,Counter,stubs,shifts,domains,feasible,pairs,lru_cache
from paired_corner import transpose

def internal(deg):
    # Indices 0..4 have all their mutual edges already decided.
    d=list(deg)
    for i in range(len(d)):
        targets=sorted(range(max(i+1,5),len(d)),key=d.__getitem__,reverse=True)
        if d[i]>len(targets):return False
        for j in targets[:d[i]]:
            d[j]-=1
            if d[j]<0:return False
    return True

def across(left,right):
    x,y=list(left),list(right)
    for i in range(len(x)):
        targets=sorted(range(5 if i<5 else 0,len(y)),key=y.__getitem__,reverse=True)
        if x[i]>len(targets):return False
        for j in targets[:x[i]]:
            y[j]-=1
            if y[j]<0:return False
    return not any(y)

def graphical(g,sign,edges):
    # The isolated label is two. The neighbor sum must be 2-v.
    req=[]
    for d,v in g:
        assert (d+2-v)%2==0
        pos=(d+2-v)//2
        req.append([d-pos,pos])
    for (i,j),e in zip(pairs,edges):
        req[i][sign[j]]-=e
        req[j][sign[i]]-=e
    if min(min(r)for r in req)<0:return False
    def split(a,b):
        return [r[b] if s==a else 0 for r,s in zip(req,sign)]
    return internal(split(0,0)) and internal(split(1,1)) and across(split(0,1),split(1,0))

@lru_cache(32768)
def test(axis,exc,edges,X,cols):
    g=tuple((d,s+1)for s,d in exc)+tuple((2*x.bit_count()-3,1)for x in cols)
    for i,(s,d)in enumerate(axis):
        if d:continue
        assert s==1
        sign=tuple(int(z==1) for z in X[i])+tuple(x>>i&1 for x in cols)
        if not graphical(g,sign,edges):return False
    return True

def run():
    tests=set()
    for i,exc,ordinary,duals,labels,key in rowgroups():
        if i==14:
            tests.update((exc,ordinary,d,e) for d in duals for e in subgraphs(labels,key))
    count=Counter()
    for exc,ordinary,d,A in sorted(tests):
        c,_=d
        before=count['kept']
        for X,cols,B,rows in both(exc,ordinary,d,A):
            count['cases']+=1
            if not test(exc,c,B,X,cols):continue
            count['left']+=1
            if not test(c,exc,A,transpose(exc,c,X),rows):continue
            count['right']+=1
            if feasible(domains(exc,rows,A),domains(c,cols,B),shifts(exc,c,X,A,B)):
                count['kept']+=1
        count['nonempty']+=int(count['kept']>before)
    print(count)

if __name__=='__main__':run()
