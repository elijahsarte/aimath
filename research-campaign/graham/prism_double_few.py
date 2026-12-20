"""OpenAI Codex. Four holes and one or two direct Z offers."""
from itertools import combinations, product
from collections import Counter


def audit():
    counts=Counter()
    for d in (1,2):
        n=5-d
        # Rows are a near claim, one flexible gateway or two ordinary gateways.
        # Global labels at a or b are assigned in order of first use.
        def visit(rows, na, nb, nf):
            if len(rows)==n:
                assert rows in [((('f',0),),)*n, ((('a',0),('b',0)),)*n]
                counts[d,'split' if na else 'flexible']+=1
                return
            options=[]
            if d==1: options.extend([(('near a',len(rows)),),(('near b',len(rows)),)])
            options.extend([(('f',i),) for i in range(nf+1)])
            for t,m in [('a',na),('b',nb)]:
                options.extend(((t,i),(t,j)) for i,j in combinations(range(m+2),2)
                               if i<m or j==m+1)
            options.extend((('a',i),('b',j)) for i,j in product(range(na+1),range(nb+1)))
            def meet(g,h):
                return g!=h and (g[0]=='f' or h[0]=='f' or g[0][-1]==h[0][-1])
            for row in options:
                if any(meet(g,h) for g in row for other in rows for h in other):
                    counts[d,'rejected prefix']+=1
                    continue
                def size(t,m):
                    return max([m]+[j+1 for a,j in row if a==t])
                visit(rows+(row,),size('a',na),size('b',nb),size('f',nf))
        visit((),0,0,0)
    for px,z in product(range(2),repeat=2):
        if px and z:
            assert (3+1)//2==2
        else:
            assert 5+z-(1-px)<=5
            assert 6-4-(1-px)-(1-z)<=1
            for sites in (1,2):
                # r,a,b, one hole from P,Z and the designated gateways.
                if 3+1+sites<=6:
                    assert 3+sites+(6-4-sites)<=5
                    counts['mark']+=1
    return counts


if __name__=='__main__':
    assert __debug__
    print(audit())
