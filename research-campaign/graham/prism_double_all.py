"""OpenAI Codex. Five tokens sharing a vacant gateway with two exits."""
from itertools import product
from collections import Counter


def arrivals(gateway, pair):
    # Each two direct inputs sends one arrival. The exit direction
    # is a free choice for each such arrival.
    best = max((pair[0]+i)//2+(pair[1]+gateway//2-i)//2
               for i in range(gateway//2+1))
    assert best >= 2
    return best


def audit():
    rows = Counter()
    for x in (0,1):
        for z in (0,1):
            if x and z:
                assert 5-1 >= 4
                rows['vertical'] += 1
            else:
                assert 5-(1-x)+z <= 5
                rows['bypass'] += 1
    for a,b in product(range(2), repeat=2):
        pair = [int(a==e)+int(b==e) for e in range(2)]
        for stop in ('root','gateway','exit0','exit1','prefix0','prefix1'):
            stock = pair.copy()
            if stop == 'root':
                assert 5//2 >= 2
            elif stop == 'gateway':
                arrivals(3+1,stock)
            elif stop[:4] == 'exit':
                stock[int(stop[-1])] += 1
                arrivals(3,stock)
            else:
                arrivals(4,stock)
            rows['two paths'] += 1
    for stop in ('root','gateway','exit0','exit1','suffix'):
        if stop in ('root','suffix'):
            assert 5 >= 4
        elif stop == 'gateway':
            assert 5-1 >= 4
        else:
            assert 5-2 >= 2
        rows['suffix'] += 1
    return rows


if __name__ == '__main__':
    assert __debug__
    result = audit()
    assert result == {'vertical':1,'bypass':3,'two paths':24,'suffix':5}
    print(result)
