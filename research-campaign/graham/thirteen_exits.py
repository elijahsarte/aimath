"""OpenAI Codex. Check doubled budgets with shared vacant destinations."""
from itertools import product

def verify():
    rows=0
    edge=[]
    for n in range(10,15):
        worst=0
        for E in range(2,n-7):
            for H,Z,S in product(range(E-1),repeat=3):
                for D in range(2*(E-H-Z-S-2)+1):
                    for common in range(Z+1):
                        for k in range(D//2+1):
                            bad=H+Z-common+S+common+k+n-E-8
                            worst=max(worst,bad)
                            if n<=13:
                                assert bad<4 and D+Z+S<8
                            rows+=1
        edge.append(worst)
    assert edge==list(range(5))
    return rows,edge

if __name__=='__main__':
    assert __debug__
    print(verify())
