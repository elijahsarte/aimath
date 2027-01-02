"""OpenAI Codex. Exact aggregate cost given individual and total credit caps."""
from itertools import product


def fee(n, total, limits):
    assert n >= 8 and total >= 0
    value = used = 0
    for i, cap in enumerate(sorted(limits, reverse=True), 1):
        used += cap
        value = max(value, 4 * min(total, used) - (n-8)*i)
    return value


def check():
    checked = 0
    for caps in product((0, 1, 3, 7), repeat=3):
        words = list(product(*(range(c+1) for c in caps)))
        for n in range(8, 39):
            best = [0]*(sum(caps)+1)
            for word in words:
                value = sum(max(n-1+4*x, 7+8*x) for x in word)
                best[sum(word)] = max(best[sum(word)], value)
            for total, opt in enumerate(best):
                assert opt == len(caps)*(n-1)+4*total+fee(n,total,caps)
                checked += 1
    n,m,p = 16,6,9
    caps = [7,7,7,3,1,0]
    room = n*p-(n-1)*m-4*(p-1)-1
    assert fee(n,p-1,caps) == 20 <= room == 21
    assert sum(max(0,4*x+8-n) for x in caps) > room
    assert 4*(p-1)-(n-8) > room
    print(checked, 'sharp bounded sums and one strict parameter comparison')


if __name__ == '__main__':
    check()
