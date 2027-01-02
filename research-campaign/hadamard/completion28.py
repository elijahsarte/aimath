"""OpenAI Codex. Count recursion nodes in the unknown internal graph."""
from center_projection28 import stars, Counter, product
from functools import lru_cache


@lru_cache(None)
def branches(cells):
    (n,d),*other=cells
    pools=[(n-1,d)]+other
    if sum(k for k,h in pools)<d:return []
    ans=[]
    def visit(i,left,picks):
        if left==0:
            picks+= [0]*(len(pools)-i)
            more=[]
            for (k,h),a in zip(pools,picks):
                if a<k:more.append((k-a,h))
                if a and h>1:more.append((a,h-1))
            ans.append((picks,tuple(sorted(more))))
        elif i<len(pools):
            for p in range(min(left,pools[i][0])+1):
                visit(i+1,left-p,picks+[p])
    visit(0,d,[])
    return ans


@lru_cache(None)
def size(cells):
    if not cells:return 1
    return sum(size(c) for _,c in branches(cells))


def partition(g):
    return tuple(sorted((n,row.count(4)) for (i,row,f),n in Counter(g).items()
                        if i==4 and 4 in row))

if __name__=='__main__':
    sizes=[size(partition(g)) for idx,K,g,delta in stars(Counter())]
    print(len(sizes),sum(sizes),max(sizes),size.cache_info())


def residual(g):
    stubs={}
    for k,(i,row,f) in enumerate(g):
        for j in row:
            stubs.setdefault((i,j),[]).append(k)
    fixed=[]
    for (i,j),a in stubs.items():
        if i>j or i==j==4:continue
        if i==j:
            assert i==3 and len(a)%2==0
            fixed.extend(zip(a[::2],a[1::2]))
        else:
            b=stubs[j,i]
            assert len(a)==len(b)
            assert min(len(set(a)),len(set(b)))==1 or all(len(g[k][1])==1 for k in a) or all(len(g[k][1])==1 for k in b)
            fixed.extend(zip(a,b))
    assert len(set(fixed))==len(fixed)
    assert 2*len(fixed)+len(stubs[4,4])==56
    return fixed


def enumerate_edges(g):
    reps={}
    for k,item in enumerate(g):
        i,row,f=item
        if i==4 and 4 in row:reps.setdefault(item,[]).append(k)
    start=sorted((len(a),item[1].count(4),a) for item,a in reps.items())
    edges=[]
    def visit(classes):
        if not classes:
            yield edges
            return
        (n,d,vertices),*rest=classes
        root=vertices[0]
        pools=[(n-1,d,vertices[1:])]+rest
        for picks,c in branches(tuple((k,h) for k,h,a in classes)):
            new=[]
            for (k,h,a),p in zip(pools,picks):
                if p<k:new.append((k-p,h,a[p:]))
                if p and h>1:new.append((p,h-1,a[:p]))
                for j in a[:p]:edges.append((root,j))
            yield from visit(sorted(new))
            del edges[-d:]
    yield from visit(start)


prime=1000000007

def reduce(H,start,stop):
    for i in reversed(range(stop,start)):
        if not H[i][i]%prime:return False
        v=pow(H[i][i],-1,prime)
        row=H[i]
        for j in range(i):
            q=v*row[j]%prime
            if q:
                r=H[j]
                for k in range(j+1):
                    r[k]=(r[k]-q*row[k])%prime
    return True


def certify():
    total=0
    for number,(idx,K,g,delta) in enumerate(stars(Counter())):
        assert [i for i,_,_ in g if i==4]
        order=sorted(range(23),key=lambda j:g[j][0]!=4)
        rank=[order.index(i) for i in range(23)]
        n=sum(i==4 for i,row,f in g)
        r=[4*K[g[j][0]][3]-1 for j in order]
        H=[[23*(24*(i==j)-1)-x*y for j,y in enumerate(r)] for i,x in enumerate(r)]
        for a,b in residual(g):
            i,j=sorted((rank[a],rank[b]))
            H[j][i]+=92
        assert reduce(H,23,n)
        base=[row[:i+1] for i,row in enumerate(H[:n])]
        count=0
        for edges in enumerate_edges(g):
            A=[row[:] for row in base]
            for a,b in edges:
                i,j=rank[a],rank[b]
                if i<j:i,j=j,i
                A[i][j]+=92
            assert reduce(A,n,0),(idx,number,edges)
            count+=1
        assert count==size(partition(g))
        total+=count
        if number%20==0:print(number,total,flush=True)
    print('all eliminated',total)
    assert number==135 and total==375809


if __name__=='__main__':certify()
