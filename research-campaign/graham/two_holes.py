"""OpenAI Codex. Simulate the clean-suffix moves including both directions of P."""
from itertools import combinations, product
from collections import Counter
from itertools import pairwise

def trial(same,g,h,p,s):
    x='x' if same else 'u'
    P=['x',*range(p),'b']
    S=[g,*range(p,p+s),'r']
    sites=set(P+S+[x,'a','b','y','z'])
    edges={frozenset(e) for e in [*pairwise(P),*pairwise(S),('x','a'),(x,'a'),
                                  ('y','b'),('a','z'),('b','z'),('z','r')]}
    B=Counter(sites-{'z','r'})
    B.update(['x',x,'y']*2)
    T=Counter(sites-{'z','r'}-set(h))
    def step(C,u,v):
        assert frozenset((u,v)) in edges and C[u]>=2
        C[u]-=2
        C[v]+=1
    def walk(C,path):
        for u,v in pairwise(path):
            step(C,u,v)
    def lift(u):
        assert B[u]>=2
        B[u]-=2
        T[u]+=1
    if T[g]:
        step(B,'x' if g=='a' else 'y',g)
        lift(g)
    elif g=='b' and T['y']:
        lift('y')
        step(T,'y','b')
        walk(B,P)
        lift('b')
    elif g=='b':
        lift('x')
        walk(T,['x','a','z'])
        walk(B,[x,'a','z'])
        walk(B,['y','b','z'])
        lift('z')
        step(T,'z','r')
        assert T['r']
        return
    elif T['x'] or T[x]:
        u,v=('x',x) if T['x'] else (x,'x')
        lift(u)
        step(T,u,'a')
        step(B,v,'a')
        lift('a')
    else:
        assert same
        step(B,'y','b')
        walk(B,P[::-1])
        lift('x')
        lift('x')
        step(T,'x','a')
        step(B,'x','a')
        lift('a')
    walk(T,S)
    assert T['r']

if __name__=='__main__':
    assert __debug__
    count=0
    for same,g,p,s in product((True,False),'ab',range(32),range(32)):
        sites='abxy' if same else 'abxyu'
        for k in range(3):
            for h in combinations(sites,k):
                trial(same,g,h,p,s)
                count+=1
    print(count)
