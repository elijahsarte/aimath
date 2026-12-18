"""OpenAI Codex. Compare packed signatures and explicit indicator Gram matrices."""
from stub_gram import solutions,check,gram,digits,pairs
from corner_total import joined,wide
from random import Random

def run():
    rng=Random(23)
    for trial in range(200):
        lo=tuple(9**rng.randrange(4)for _ in range(3))
        hi=tuple(9**rng.randrange(4)for _ in range(5))
        masks=[rng.sample(range(5),2)for _ in lo]+[rng.sample(range(5),3)for _ in hi]
        attached=lo+hi
        V=tuple(tuple(int(j in row) for j in range(5))for row in masks)
        W=[]
        v=[]
        for j in range(5):
            a=sum(row[j]for row in V[:3])
            b=sum(row[j]for row in V[3:])
            z=sum(t*row[j]for row,t in zip(V,attached))
            W.append((a,b)+digits(z))
            v.append((a,b,tuple(sorted({z,rng.randrange(9**4)}))))
        H=tuple(sum(row[i]*row[j] for row in V)for i,j in pairs)
        assert tuple(W) in set(solutions(v,lo,hi))
        assert check(gram(lo,hi),tuple(W),H)
        bad=(9,)+H[1:]
        assert not check(gram(lo,hi),tuple(W),bad)
        v[0]=(v[0][0],v[0][1],(rng.randrange(9**4),))
        assert bool(list(solutions(v,lo,hi)))==joined(v,lo,hi,2*wide(sum(lo))+3*wide(sum(hi)))
    print('PASS',200)

if __name__=='__main__':run()
