"""OpenAI Codex. Exact endpoint tests for the finite-radius estimate."""
from fractions import Fraction as Q


if __name__ == '__main__':
    tested = 0
    for R in range(10):
        for eps in (Q(1,10),Q(1,15),Q(1,100),Q(1,178)):
            current = Q(1)
            for d in range(1,200):
                after = max(Q(0),current-eps/d) if d > R else current
                assert (current-after)*d <= eps
                current = after
                tested += 1
    for i in range(1001):
        eta = Q(i,120000)
        assert (1+eta)**3 <= (1+6*eta)*(1-eta)**2
        tested += 1
    print(tested)
