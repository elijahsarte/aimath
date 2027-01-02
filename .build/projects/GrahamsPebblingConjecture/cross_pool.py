"""OpenAI Codex. Exact local optimization and a strict two-hop comparison."""
from itertools import product


def fee(n, vector):
    return sum(max(0,4*c+8-n) for c in vector)


def check():
    tested = 0
    for leaves in range(1,5):
        for limit in range(5):
            opt = [0]*41
            for xs in product(range(2*limit+2),repeat=leaves):
                remain = limit-sum(x//2 for x in xs)
                if remain < 0:
                    continue
                for n in range(12,41):
                    opt[n] = max(opt[n],fee(n,(remain,*xs)))
            for n in range(12,41):
                assert opt[n] == max(0,8*limit+12-n)
                tested += 1
    print(tested, 'exact neighborhood maxima')
    # Balanced double star, two centers each with l pendant leaves.
    # A diameter path and the remaining singleton edges give p=m+4.
    count=0
    for l in range(2,26):
        m=2*l+2
        p=m+4
        for n in range(12,41):
            room=n*p-1-(n-1)*m-4*(p-1)
            caps=[7]*l+[3]*l+[1,0]
            old=max(4*min(p-1,sum(caps[:i]))-(n-8)*i for i in range(m+1))
            new=max(0,20-n)+max(0,36-n)
            if new<=room<old:
                if count==0:
                    print(m,n,room,old,new)
                count+=1
    print(count,'strict double-star comparisons')
    assert count


if __name__=='__main__':
    check()
