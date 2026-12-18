"""OpenAI Codex. Incremental cross-type matching inequalities for the even cases."""
from split34 import inputs,survivors,Counter,fast,lru_cache
from edge_projection28 import project,sandwich
from math import lcm


@lru_cache(16384)
def graphical(a,b,internal):
    for k in range(1,len(a)+1):
        cap=sum(min(z,k)for z in (b[k:] if internal else b))
        if internal:cap+=k*(k-1)
        if sum(a[:k])>cap:return False
    return True


def lists(K,L,stats):
    _,_,x,N,delta=project(K,L)
    D=tuple(t for t,d,w,u in K)
    scale=lcm(*(24+sign*4*d for t,d,w,u in K for sign in (-1,1)))
    goal=scale*delta
    opts=[]
    base=sum(t*v for t,v in zip(D,x))
    for i,(t,d,w,u) in enumerate(K):
        group=[]
        constant=24*x[i]-base-N*(4*u-1)
        for rows in fast(t,i,d,tuple(L[i]),D):
            f=tuple(constant+4*sum(x[j]for j in r)for r in rows)
            norm=sum(v*v for v in f)
            lower=norm*(scale//(24+4*d))
            if lower>goal:continue
            cap=[tuple(sorted((r.count(j)for r in rows if j in r),reverse=True))for j in range(len(K))]
            if not graphical(cap[i],cap[i],True):continue
            points=[tuple(sorted(v for r,v in zip(rows,f)for k in r if k==j))for j in range(len(K))]
            group.append((lower,norm*(scale//(24-4*d)),norm,cap,points,rows,f))
        if not group:return
        opts.append(group)
    order=sorted(range(len(K)),key=lambda i:len(opts[i]))
    smallest=[0]
    largest=[0]
    for i in reversed(order):
        smallest.append(smallest[-1]+min(z[0] for z in opts[i]))
        largest.append(largest[-1]+max(z[1] for z in opts[i]))
    assigned={}
    def visit(idx,lo,hi,norm,minimum,maximum):
        if idx==len(order):
            stats['graphic']+=1
            if norm**2>delta*(24*norm+4*maximum) or 320*delta>24*norm-4*minimum:return
            stats['chord']+=1
            rows=[(i,r,v)for i in range(len(K))for r,v in zip(*assigned[i][-2:])]
            if sandwich(K,rows,delta,stats):
                stats['survive']+=1
                yield [r for i,r,v in rows]
            return
        i=order[idx]
        left=len(order)-idx-1
        edges=[j for j in order[:idx] if L[i][j]]
        for opt in opts[i]:
            low,high,e,cap,points,_,_=opt
            if lo+low+smallest[left]>goal or hi+high+largest[left]<goal:continue
            if any(not graphical(cap[j],assigned[j][3][i],False)for j in edges):continue
            a=points[i]
            down=minimum+sum(v*w for v,w in zip(a,reversed(a)))
            up=maximum+sum(v*v for v in a)
            for j in edges:
                b=assigned[j][4][i]
                a=points[j]
                down+=2*sum(v*w for v,w in zip(a,reversed(b)))
                up+=2*sum(v*w for v,w in zip(a,b))
            assigned[i]=opt
            yield from visit(idx+1,lo+low,hi+high,norm+e,down,up)
            del assigned[i]
    yield from visit(0,0,0,0,0,0)


def replay(m):
    out=[]
    total=Counter()
    for i,(r,K,b,vs) in enumerate(inputs(m)):
        s=Counter()
        for L in survivors(K,b,s):
            group=list(lists(K,L,s))
            if group:
                s['live']+=1
                out.append([i,L,group])
        fast.cache_clear()
        print(m,i,s,flush=True)
        total.update(s)
    print(m,'total',total,flush=True)
    return out



def cache_path(m):
    from pathlib import Path
    return Path(__file__).with_name('walk_even'+str(m)+'.txt')


def compact(m,text):
    import base64,zlib
    packed=base64.b85encode(zlib.compress(text.encode(),9)).decode()
    with cache_path(m).open('x')as f:
        for i in range(0,len(packed),100):print(packed[i:i+100],file=f)


def contents(m):
    import base64,zlib
    return zlib.decompress(base64.b85decode(''.join(cache_path(m).read_text().split()))).decode()


if __name__=='__main__':
    import sys,json
    from pathlib import Path
    m=int(sys.argv[1])
    result=replay(m)
    if m==34:
        reference=json.loads(Path(__file__).with_name('split34.json').read_text())
        assert all(i==1 for i,L,group in result)
        assert sorted(reference)==sorted([L,list(map(list,r))]for i,L,group in result for r in group)
    else:
        text=json.dumps(result,separators=(',',':'))+'\n'
        if '--export' in sys.argv:compact(m,text)
        assert contents(m)==text
