"""OpenAI Codex. Exact two-layer relay checks. Arrays exclude the root."""
def move(row,i):
    assert row[i]>=2
    row[i]-=2
    row[i+1]+=1

def relay(n,hole,initial,vertical):
    b=[initial]+[1]*(n-1)+[0]
    t=[int(i!=hole) for i in range(n)]+[0]
    for i in range(n):
        if i==0 or i==hole:
            k=vertical if i==0 else 1
            assert b[i]>=2*k
            b[i]-=2*k
            t[i]+=k
        move(t,i)
        if i<hole:
            move(b,i)
    assert t[n]==1

def run():
    checks=0
    for n in range(1,51):
        for w in range(-1,n):
            relay(n,w,4,2 if w==0 else 1)
            checks+=1
            if w!=0:
                # One resident pair and a relay via a with the local spare.
                relay(n,w,2+1+(1+1)//2,1)
                # Vacant source with two resident pairs and another relay.
                if w>0:
                    b=[4+1+(1+1)//2]+[1]*(n-1)+[0]
                    t=[int(i not in (0,w)) for i in range(n)]+[0]
                    for i in range(n):
                        if i in (0,w):
                            k=2 if i==0 else 1
                            assert b[i]>=2*k
                            b[i]-=2*k
                            t[i]+=k
                        move(t,i)
                        if i<w:
                            move(b,i)
                    assert t[n]==1
                checks+=1+(w>0)
    print(checks)

if __name__=='__main__':
    assert __debug__
    run()
