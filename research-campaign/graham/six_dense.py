"""OpenAI Codex. Saturated seven donor routing by prefix exhaustion."""
from itertools import combinations,combinations_with_replacement
from collections import Counter

def solve(rows,groups):
    # Two exceptional groups followed by singletons. Keep their direct
    # tokens for both target groups and match transfers from the others.
    size=max(groups)+1
    outs={}
    for i,row in enumerate(rows):
        for y,b in row:
            outs.setdefault(y,set()).add(b)
            if groups[i]<2:
                outs[y].add(groups[i])
    offers=[[] for _ in range(size)]
    for i,row in enumerate(rows):
        for y,_ in row:
            for g in outs[y]:
                if groups[i]!=g:
                    offers[g].append((i,y))
    def allocate(targets,tokens,spares):
        if not targets:
            return True
        return any(allocate(targets[1:],tokens|{i},spares|{y})
                   for i,y in offers[targets[0]] if i not in tokens and y not in spares)
    for a,b in combinations(range(size),2):
        needs=[a]*(1+(a>=2))+[b]*(1+(b>=2))
        if allocate(needs,{i for i,g in enumerate(groups) if g in (a,b)},set()):
            return True
    return False

def check(empty=False):
    groups=(0,0,0,1,1,2,3) if empty else (0,0,1,1,2,3,4)
    count=Counter()
    def visit(cols,rows,n):
        if len(rows)>=4 and solve(rows,groups):
            count[len(rows)]+=1
            return
        if len(rows)==7:
            raise AssertionError(rows)
        a,b=cols[len(rows)]
        for x in range(n+1):
            for y in range(max(n,x+1)+1):
                if x!=y:
                    visit(cols,rows+(((x,a),(y,b)),),max(n,x+1,y+1))
    if empty:
        for pair in combinations_with_replacement(((0,2),(0,3),(2,3)),2):
            visit(((2,3),)*3+pair+((0,3),(0,2)),(),0)
        assert count=={7:92606,6:40014,4:9574,5:4176}
        print(count,flush=True)
        return
    choices=list(combinations((2,3,4),2))
    pairs=list(combinations_with_replacement(choices,2))
    for first,second in combinations_with_replacement(pairs,2):
        visit(first+second+tuple(reversed(choices)),(),0)
    assert count=={5:119508,6:41929,4:27465,7:2391}
    print(count,flush=True)

if __name__=='__main__':
    assert __debug__
    check(True)
    check()
