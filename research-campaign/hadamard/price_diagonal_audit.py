"""OpenAI Codex. All inactive endpoint splits and active budgets through degree four."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import ceil

def verify():
    assert 8*max(sum((a-3)**2 for a in profile) for profile in [
        [1]*4+[2]*3+[3]*14+[4]*2,
        [0]+[1]*3+[2]*2+[3]*15+[4]*2])<=263
    charges=[]
    for l in range(1,5):
        for b in range(5-l):
            x=Q(8*l,11-2*b)
            y=Q(2*(11-2*b),l)
            assert x*y==16 and y*l+4*b==22
            assert x<=4 and 3465%x.denominator==0
            charges.append(x)
    count=tight=0
    for d in (1,2,3):
        for costs in combinations_with_replacement(charges,3-d):
            exact=24-4*d-sum(costs,Q(0))
            D=3465*(24-4*d)-sum(int(3465*t)for t in costs)
            coef=(49152*3465+D-1)//D
            assert D==3465*exact and 12<=exact
            assert coef==ceil(49152/exact)<=4096
            tight+=coef==4096
            count+=1
    print('PASS',len(charges),count,tight)

if __name__=='__main__':
    assert __debug__
    verify()
