"""OpenAI Codex. Exact budgets for even n, k=n-2, F=n+d."""
from collections import Counter


def audit():
    counts = Counter()
    for d in range(21):
        for n in range(8*d+14, 201, 2):
            k, F, c = n-2, n+d, n//2+d
            assert k-c >= 1
            for t in range(4,c+2):
                s = min(t,F-t)
                # Increasing s by one raises s+floor(2(F-t-s)/(t-1))
                # by zero or one. For j>0 maximize with that restriction.
                s1 = min(s,F-t-(t-1+1)//2)
                if s1 > 0:
                    assert t+s1+2*(F-t-s1)//(t-1) < n-1
                if t+s >= n-1:
                    assert n-1-t > d+3
                    assert t-1 > d+1
                    counts['large'] += 1
                counts['centers'] += 1
            assert k-2-(2*F-8)//4 >= 3
            assert k-2-(2*d+3) >= 4
            for h in (0,1):
                E = 2*d+h
                assert n-h-E > h+3*E
                # At most E earlier high tips and three prior marks.
                assert k-(E+1)-(E+3) >= E+4
                assert n-2-E-4 >= 5
                assert c-2-2-2*E >= 1
                counts['paths'] += 1
            for l in range(1, n):
                for loss in range(3):
                    minimum = 2+loss
                    assert minimum+max(0,l-1-loss) > l
                    counts['late'] += 1
            counts['sizes'] += 1
    return counts


if __name__ == '__main__':
    assert __debug__
    print(audit())
