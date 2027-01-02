"""OpenAI Codex. Assign ordinary attachment vectors to transpose corner masks."""
from stub_gram import patterns,viable,projected,solutions,check,gram,intersections,records,lru_cache,digits,Counter
from isolated_corner import test,transpose
from paired_corner import other

@lru_cache(2048)
def banks(exc,o,c,T,B,A):
    X=tuple(tuple(s*x for x in row)for (s,d),row in zip(exc,T))
    Y=transpose(exc,c,X)
    return tuple(masks for e,masks in other(c,exc,o,Y)if e==B and test(c,exc,A,Y,masks))

@lru_cache(8192)
def match(lo,hi,W,masks):
    target=tuple(tuple(col[2:])for col in W)
    order=sorted([(digits(x),d)for d,values in enumerate((lo,hi),2)for x in values if x],
                 key=lambda p:(sum(p[0]),p[1]==2,p[0]),reverse=True)
    rem=[[sum(x[h]for x,d in order[i:])for h in range(4)]for i in range(len(order)+1)]
    @lru_cache(4096)
    def visit(i,left,need,last):
        if i==len(order):
            return not any(any(r)for r in need)
        x,d=order[i]
        previous=-1
        for k,m in enumerate(left):
            if m<last or m==previous or m.bit_count()!=d:continue
            previous=m
            new=[]
            for j,row in enumerate(need):
                if m>>j&1:
                    a=tuple(t-u for t,u in zip(row,x))
                    if min(a)<0:break
                    new.append(a)
                else:
                    if any(t>u for t,u in zip(row,rem[i+1])):break
                    new.append(row)
            else:
                limit=m if i+1<len(order)and order[i+1]==order[i] else 0
                if visit(i+1,left[:k]+left[k+1:],tuple(new),limit):return True
        return False
    result=visit(0,masks,target,0)
    visit.cache_clear()
    return result

def accept(exc,o,w,A,leaf,h,lo,hi):
    for T,variants in patterns(exc,o,w,A,True).items():
        if not viable(*projected(exc,len(lo),A,leaf,h),T):continue
        for v,B in variants:
            for W in solutions(v,lo,hi):
                if not check(gram(lo,hi),W,intersections(T,w[0],B)):continue
                if any(match(lo,hi,W,masks)for masks in banks(exc,o,w[0],T,B,A)):return True
    return False

def run(profile):
    hist=Counter()
    for i,exc,o,dual,graphs,leaf,h,lo,hi in records():
        if i!=profile or not dual:continue
        hist['before']+=1
        hist['after']+=int(any(accept(exc,o,w,A,leaf,h,lo,hi)for A in graphs for w in dual))
        if hist['before']%500==0:print(hist,match.cache_info(),flush=True)
    print('PASS',profile,hist,match.cache_info())

if __name__=='__main__':
    import sys
    run(int(sys.argv[1]))
