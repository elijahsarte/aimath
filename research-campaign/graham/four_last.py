"""OpenAI Codex. Verify local stock balances for the joint A,J lift."""
from collections import Counter

def check():
    counts = Counter()
    # T relay names R,S,L,V. V=S=J for the short route.
    for short in (False, True):
        for live in ('R', 'L'):
            for via in (('S',) if short else ('R','S','V')):
                if live == via:
                    continue
                # S,V see B and cannot be live sites.
                stock = Counter({x:1 for x in ('R','S','L','V')})
                target = 'S' if short else 'B'
                stock[target] = 0
                stock['A'] = 1  # M plus the D spare transferred
                stock[live] += 1
                def move(x,y):
                    assert stock[x]>=2
                    stock[x]-=2
                    stock[y]+=1
                cost=0
                for relay in ('R','S'):
                    n=3 if relay in (live,via) and relay!=target else 1
                    cost+=n
                    stock[relay]+=(1+n)//2
                if not short:
                    assert (cost>4)==(live=="R" and via=="S")
                    # Use disjoint base prefixes instead.
                    outputs=Counter(A=1)
                    for dest in ("A","B","B"):
                        outputs[dest]+=((1+1)//2+1)//2
                    assert outputs==Counter(A=2,B=2)
                    counts["base"]+=1
                    continue
                assert cost<=4
                if live!=via:
                    move(live,via)
                if not short:
                    move(via,target)
                    move('S',target)
                move('R','A')
                assert stock['A']==stock[target]==2
                counts[cost]+=1
    print(counts)

if __name__=='__main__':
    assert __debug__
    check()
