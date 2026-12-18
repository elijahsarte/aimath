"""OpenAI Codex. Gram of ordinary attachment counts and exceptional masks."""
from corner_total import wide,attain,patterns,projected,viable,records,Counter,lru_cache
from corner_gram import psd
from corner_count import sums,pairs

def digits(x):
    return tuple(x//9**h%9 for h in range(4))

@lru_cache(8192)
def gram(lo,hi):
    rows=[(int(k==0),int(k==1))+digits(x)for k,values in enumerate((lo,hi))for x in values]
    return tuple(tuple(sum(r[i]*r[j]for r in rows)for j in range(6))for i in range(6))

@lru_cache(8192)
def intersections(T,c,B):
    return tuple(v-sum(t[i]*c[i][0]>0 and t[j]*c[j][0]>0 for t in T[:5])
                 for v,(i,j)in zip(sums(c,B),pairs))

@lru_cache(8192)
def check(G,W,H):
    M=[list(row)+[col[i]for col in W]for i,row in enumerate(G)]
    M.extend([[0]*11 for j in range(5)])
    for j,z in enumerate(W):
        M[6+j][6+j]=sum(z[:2])
    for x,(i,j) in zip(H,pairs):M[6+i][6+j]=x
    return psd(M)

def solutions(v,lo,hi):
    bins=[]
    for a,b,z in v:
        available=attain(lo,hi,a,b)
        values=tuple((wide(x),x)for x in z if x in available)
        if not values:return
        bins.append(values)
    order=sorted(range(5),key=lambda i:len(bins[i]))
    a,b,c,d,e=order
    target=2*wide(sum(lo))+3*wide(sum(hi))
    if not sum(row[0][0]for row in bins)<=target<=sum(row[-1][0]for row in bins):return
    seen={}
    for x,p in bins[c]:
        for y,q in bins[d]:seen.setdefault(x+y,[]).append((p,q))
    for x,l in bins[a]:
        for y,m in bins[b]:
            for z,n in bins[e]:
                for p,q in seen.get(target-x-y-z,()):
                    chosen=dict(zip(order,(l,m,p,q,n)))
                    yield tuple((i,j)+digits(chosen[k])for k,(i,j,_)in enumerate(v))

def accept(exc,o,w,A,leaf,h,lo,hi):
    for T,variants in patterns(exc,o,w,A,True).items():
        if not viable(*projected(exc,len(lo),A,leaf,h),T):continue
        for v,B in variants:
            for W in solutions(v,lo,hi):
                if check(gram(lo,hi),W,intersections(T,w[0],B)):return True
    return False

def run():
    hist=Counter()
    for i,exc,o,dual,graphs,leaf,h,lo,hi in records():
        hist[i,'before']+=int(bool(dual))
        hist[i,'after']+=int(any(accept(exc,o,w,A,leaf,h,lo,hi)for A in graphs for w in dual))
        if hist[i,'before']%2000==0:print(hist,check.cache_info(),flush=True)
    print('PASS',hist,check.cache_info())

if __name__=='__main__':run()
