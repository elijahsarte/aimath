"""OpenAI Codex. Two exits on an occupied direct gateway."""
from collections import Counter

def audit():
    stats=Counter()
    for i in range(1,6):
        for j in range(6-i):
            k=5-i-j
            if not j:stats['common']+=1
            elif min(i,j)==1:
                assert max(i+k,j+k)>=4
                stats['avoid']+=1
            else:
                for g,c in [(1,0),(0,1)]+[(1,1)]*(k>0):
                    for d in (i+k-g,j+k-c):
                        assert 1<=d<=4 and d+(4-d+1)//2>=3
                        stats['retained']+=1
                assert i+j+k==5 and max(i+k,j+k)>=3
                if k==0:
                    assert (i,j) in [(3,2),(2,3)]
                    assert (i+1)//2+(j-2)==2
                    stats['vertical']+=1
    for q in (2,3,4):
        for g in (1,2):
            for other in range(2*(q-2)+1):
                missing=6-g-other
                if q==4:
                    assert missing>=0
                    if not missing:assert g==2 and other==4
                elif q==3:assert missing>=2
                else:assert missing>2
                stats['five']+=1
    assert (3+1)//2==4//2==2
    return stats

if __name__=='__main__':
    assert __debug__
    print(audit())
