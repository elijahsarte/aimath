"""OpenAI Codex. Test simultaneous vertical routes on three exits."""
from itertools import product


def audit():
    for sizes in [(5,0,0),(4,1,0),(3,2,0),(3,1,1),(2,2,1)]:
        rows=sum(((x,)*n for x,n in zip(((0,1),(0,2),(1,2)),sizes)),())
        d=[sum(i in row for row in rows) for i in range(3)]
        print(sizes,d)
        for i,n in enumerate(d):
            residual=[(a,b,c) for a,b in product(range(2),repeat=2)
                      for c in range(n+1) if max((n-m+1)//2//2+a+(b+m)//2 for m in range(c+1))<2
                      and ((n+1)//2+b)//2+a<2]
            assert all(not a for a,b,c in residual if n>=3)
            assert all(not b for a,b,c in residual if n==5)
            print(i,residual)
if __name__=='__main__':
    audit()
