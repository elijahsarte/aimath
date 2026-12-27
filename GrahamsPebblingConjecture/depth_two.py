"""Exhaust the branch inequalities with aggregate fiber masses and charges."""


def check(n, k):
    for mass in range(5*n+1):
        for b in range((mass+1)//2, min(mass, (mass+n)//2)+1):
            for children in range((k+4)*n+1):
                available = max(0, children-k*n)
                for t in range(n+1):
                    if b+children <= (k+2)*n+t:
                        continue
                    if b > n+t:
                        assert mass-b >= t and b-t > n
                    else:
                        take = n+2*t-b
                        assert 0 <= take < available
                        assert mass+take >= n+2*t
                for pairs in range(available, available+n+1):
                    full = mass+pairs
                    if full > (k+4)*n:
                        continue
                    # If no direct delivery, swept charge <= n.
                    p = max(0, full-n)
                    if full+children > (k+2)*n+p:
                        assert available > max(0, n-mass)


if __name__ == "__main__":
    for n in range(1, 17):
        for k in range(1, 7):
            check(n, k)
    print("96 branch parameter pairs passed")
