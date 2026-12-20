"""OpenAI Codex. Exhaust short contracted bypasses with and without Z."""
from collections import Counter
from itertools import permutations, product


def verify(path, target, u):
    # D sources x,y (one and four tokens), gateway Z can send to d.
    # Contract all unmarked interior sites to the indicated path.
    D = Counter(x=3,y=9,G=1,d=1,e=1,i=1,j=1)
    T = Counter({v:1 for v in 'xyGZdeij' if v not in target})
    edges = set(zip(path,path[1:])) | {('x','Z'),('Z','d'),('y','G'),('G','a'),('G','b')}
    edges |= {(v,'r') for v in 'abde'}
    def move(A,v,w,B=None):
        if B is None:
            assert (v,w) in edges
            B = A
        else:
            assert v == w and A is D and B is T
        assert A[v] >= 2
        A[v] -= 2
        B[w] += 1
    def through(stop):
        for v,w in zip(path,path[1:]):
            if v == stop:
                break
            if v == 'Z':
                move(D,'x','Z')
            move(D,v,w)
    def via(exit):
        for _ in range(3):
            move(D,'y','G')
        for _ in range(2):
            move(D,'G',exit)
    if 'G' in path:
        through(u)
        move(D,u,u,T)
        move(T,u,'r')
        case = 'transfer'
    elif 'Z' in path:
        through('Z')
        move(D,'x','Z')
        move(D,'Z','d')
        move(D,'d','r')
        via('a')
        move(D,'a','r')
        case = 'Z'
    elif u in 'ab':
        v = path[-2]
        through(v)
        move(D,v,v,T)
        move(T,v,u)
        via(u)
        move(D,u,u,T)
        move(T,u,'r')
        case = 'match'
    else:
        through(u)
        move(D,u,'r')
        via('a')
        move(D,'a','r')
        case = 'double'
    assert D['r'] >= 2 or T['r'] >= 1
    return case


def audit():
    counts = Counter()
    for flags in product((0,1),repeat=8):
        target = set('rab') | {v for v,h in zip('xyGZdeij',flags) if h}
        if len(target)>6 or not target.intersection('yG'):
            continue
        assert 5-int('y' in target)+int('G' not in target) <= 5
        marks = (target-{'y','r'}) | {'G'}
        for m in range(1,6):
            for middle in permutations('xGZij',m):
                if middle[-1]=='x' or middle[0]=='Z':
                    continue
                for u in 'abde':
                    path = ('y',)+middle+(u,)
                    if len(marks.intersection(path)) <= 1:
                        counts[verify(path,target,u)] += 1
    return counts


if __name__ == '__main__':
    assert __debug__
    print(audit())
