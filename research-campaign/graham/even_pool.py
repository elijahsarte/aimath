"""OpenAI Codex. Boundary vote profiles and possible pair landing sites."""
from itertools import combinations_with_replacement

def check():
    profiles=0
    for N in (4,6,8,10):
        for H in range(10):
            for T in range(17):
                W=2*H+4+T
                for M in range(W+1):
                    for L in range(M,W+1):
                        if L+(N-1)*M<N*W//2:
                            continue
                        if L==M==W//2:
                            assert T%2==0
                        elif M>=H+3:
                            assert L+M>W
                        else:
                            assert L>=H+2+2*T and T<=H+2
                            assert T==0 or 2*((L-H+1)//2)>T+2
                        profiles+=1
    count=0
    for m in range(2,8):
        states=[(s,t) for s in (0,1,3) for t in range(4-s)]
        for state in combinations_with_replacement(states,m):
            emits=sum((s+t)//2 for s,t in state)
            for frozen in range(2-emits):
                if sum((s+1)//2+t for s,t in state)+frozen<m+1:
                    continue
                for i in range(m):
                    for j in range(i):
                        prices=[]
                        for dest in (i,j):
                            pairs=[4]*frozen
                            for k,(s,t) in enumerate(state):
                                units=[1]*s+[2]*t+[4]*(k==dest)
                                pairs.extend(x+y for x,y in zip(units[::2],units[1::2]))
                            if len(pairs)>=2:
                                prices.append(sum(sorted(pairs)[:2]))
                        assert prices and min(prices)<=10
                        count+=1
    return profiles,count

if __name__=='__main__':
    assert __debug__
    print(check())
