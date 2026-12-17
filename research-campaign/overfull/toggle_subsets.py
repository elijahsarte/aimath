"""OpenAI Codex. Exact envelope of necessary scalar bounds on every toggle subset."""


def aggregate(a, b, j):
    r = a+b
    assert r >= 4
    return min((r+2*j-2+2*a*b)//(r-2),
               (2*j-r+2*a*r-a*a)//(r+a-3))


def verify():
    total = improved = extra = 0
    for j in range(2,81):
        caps = {}
        for r in range(4,33):
            for w in range(r+1):
                b = r-w
                raw = aggregate(w,b,j)
                cap = min([raw]+[caps[v] for v in ((w-1,b),(w,b-1)) if v in caps])
                caps[w,b] = cap
                assert (cap > j+1) == ((w,b,j) == (2,2,2))
                if r <= 12:
                    assert cap == min(aggregate(a,d,j) for a in range(w+1)
                                      for d in range(b+1) if a+d >= 4)
                total += 1
                improved += cap < raw
                extra += r > 4 and (r+2*j-2)//(r-4) < cap
        if j == 3:
            assert aggregate(4,4,j) == 5 and caps[4,4] < 5
            print('eight toggles',caps[4,4])
    print(total,improved,extra)


if __name__ == '__main__':
    verify()
