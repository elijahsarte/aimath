"""OpenAI Codex. Recover all candidate central row masks before graph completion."""
from ordinary_row import lru_cache,code,powers,extend,combinations
from stub_joint import records,both,Counter

@lru_cache(512)
def enumerate_half(cols):
    values=[{} for _ in range(10)]
    for mask in range(512):
        x=sum(code(v) for k,v in enumerate(cols) if mask>>k&1)
        values[mask.bit_count()].setdefault(x,[]).append(mask)
    return values

@lru_cache(32768)
def bank(exc,c,X,cols,mask,neighbors):
    pos=tuple((mask>>j&1)==(s>0) for j,(s,d)in enumerate(c))
    n=13-sum(pos)
    target=0
    for i,(s,d)in enumerate(exc):
        v=(23+3+4+3*s+s*(4*(i in neighbors)-1))
        matches=v//4-sum(z>0 and b for z,b in zip(X[i],pos))
        if not 0<=matches<=n:return ()
        target+=powers[i]*matches
    left,right=enumerate_half(cols[:9]),enumerate_half(cols[9:])
    return tuple(a|(b<<9) for i in range(max(0,n-9),min(9,n)+1)
                 for x,choices in left[i].items()
                 for b in right[n-i].get(target-x,())for a in choices)

def run():
    seen=set()
    hist=Counter()
    for profile,e,o,dual,graphs,leaf,h,lo,hi in records():
        if profile!=14:continue
        for A in graphs:
            for w in dual:
                if (e,o,w,A)in seen:continue
                seen.add((e,o,w,A))
                for X,cols,B,rows in both(e,o,w,A)[::500]:
                    for m in set(rows):
                        deg=2*m.bit_count()-3
                        for size in range(1+deg):
                            for n in combinations(range(5),size):
                                if any(e[i][1]==0 for i in n):continue
                                b=bank(e,w[0],X,cols,m,n)
                                assert bool(b)==extend(e,w[0],X,cols,m,n)
                                hist[len(b)]+=1
    print(sum(hist.values()),sum(k*v for k,v in hist.items()),hist[0],hist[1],max(hist),hist.most_common(10))

if __name__=='__main__':run()
