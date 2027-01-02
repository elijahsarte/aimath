"""OpenAI Codex. Independent five-hole live-mask coverage audit."""
from itertools import combinations_with_replacement,permutations,product
from collections import Counter
from three_spread import classify

def slots(rows,bits):
    return [sum(bool(x&j) for x in rows) for j in bits]

def four():
    ans=Counter()
    for r in combinations_with_replacement(range(1,16),6):
        d=sorted(slots(r,(1,2,4,8)))
        if d[-1]>2:continue
        if d[0]==0:
            assert d==[0,2,2,2] and all(x.bit_count()==1 for x in r)
            ans['missing']+=1
        else:
            assert all(x.bit_count()==1 for x in r) or sum(d) in (7,8)
            ans['mixed' if sum(d)>6 else 'singleton']+=1
    for r in combinations_with_replacement(range(1,8),5):
        d=sorted(slots(r,(1,2,4)))
        if d[-1]>2:continue
        assert d in ([1,2,2],[2,2,2])
        ans['isolated mixed' if sum(d)>5 else 'isolated singleton']+=1
    return ans

def three():
    ans=Counter()
    for r in combinations_with_replacement(range(1,16),6):
        # A, B, C have bits 1,2,4. Z has bit 8.
        a,b,c=slots(r,(1,2,4))
        if max(a,b,c)>2:continue
        if any(r[i]&8 and r[j]&8 and r[k]&4 for i,j,k in permutations(range(6),3)):continue
        n=r.count(8)
        live=[x for x in r if x!=8]
        if n==0:
            assert (a,b,c)==(2,2,2)
            ans['six live']+=1
        elif n==1:
            if a+b+c==6:
                assert sorted((x&7).bit_count() for x in live)==[1,1,1,1,2]
                assert all(not x&8 for x in live)
                ans['one mixed']+=1
            else:
                assert sorted((a,b,c))==[1,2,2]
                assert all(not x&8 or x==12 for x in live)
                ans['one plain']+=1
        else:
            assert not c
            if n==2:
                assert (a,b)==(2,2)
                ans['two']+=1
            elif n==3:
                old=[x&3 | ((x&8)>>1) for x in live]
                ans['three '+classify(old)]+=1
            elif n==4:
                u,v=live
                split=bool((u&1 and v&2) or (u&2 and v&1))
                ans['four split' if split else 'four same']+=1
            else:
                assert n in (5,6)
                ans[n]+=1
    return ans

def blockers():
    # The two live rows L,M see A,B respectively. Each may see both.
    # Positions 0,1 stand for the packed relays R,S, and 2,3 are
    # arbitrary other far sites. I,J block the two packed paths.
    ans=Counter()
    for i,j in product(('R','A'),('S','B')):
        for x,y in product(range(4),repeat=2):
            for a,b in product((1,3),(2,3)):
                if x==y and a!=b:continue
                if any(v<2 and not mask&(1<<v) for v,mask in ((x,a),(y,b))):continue
                if i=='R' and x not in ({0,1} if j=='S' else {0}):continue
                if j=='S' and y not in ({0,1} if i=='R' else {1}):continue
                if (i=='A' or x==0) and (j=='B' or y==1):
                    ans['aligned']+=1
                elif x!=y:
                    assert (i,j,x,y,a,b)==('R','S',1,0,3,3)
                    ans['swap']+=1
                else:
                    assert (i,j,a,b)==('R','S',3,3) and x<2
                    # X has four original pairs, common donor two.
                    # Transfer one pair and one X receipt with the spare.
                    D=[9,5,1,1,0,0]   # X, common donor, other relay, opposite gate, exit, root
                    T=[0,0,0,1,0,0]
                    def move(layer,v,target,u):
                        assert layer[v]>=2
                        layer[v]-=2
                        target[u]+=1
                    move(D,1,T,1)
                    move(D,0,D,1)
                    move(D,1,T,1)
                    move(T,1,T,3)
                    move(T,3,T,4)
                    move(D,1,D,3)
                    for _ in range(3):move(D,0,D,2)
                    for _ in range(2):move(D,2,D,3)
                    for _ in range(2):move(D,3,D,4)
                    move(D,4,T,4)
                    move(T,4,T,5)
                    assert T[5]
                    ans['collision']+=1
    return ans

def claims():
    # With one isolation a live token sees two gateways of one
    # column or is a near claim. Location of Z is c (bit 4).
    counts=Counter()
    for claim in (1,2,4):
        for rows in combinations_with_replacement(range(1,16),5):
            if any(x&claim for x in rows):continue
            if max(slots(rows,(1,2,4)))>2:continue
            # With no Z-only token the four other slots do not fit.
            assert 8 in rows
            if claim!=4:continue  # a packed alternative from a Z-only donor combines
            if sum(bool(x&8) for x in rows)>=2:continue   # price at c
            assert rows==(1,1,2,2,8)
            counts['isolated c']+=1
    return counts

if __name__=='__main__':
    assert __debug__
    a,b,c,d=four(),three(),blockers(),claims()
    print(a,b,c,d,sep='\n')
    assert a=={'mixed':49,'singleton':6,'missing':4,'isolated singleton':3,'isolated mixed':3}
    assert b=={'six live':5,'one mixed':3,'one plain':4,'two':9,
               'three singleton':14,'three two AZ':4,'three AB':2,
               'four split':15,'four same':6,5:6,6:1}
    assert c['swap']==1 and c['collision']==2
    assert d=={'isolated c':1}
