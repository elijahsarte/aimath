"""OpenAI Codex. All source partitions, forced vacancies and reserve transfers."""
from collections import Counter
from itertools import permutations


def partitions(length, row=()):
    if len(row) == length:
        yield row
        return
    for v in range(max(row,default=-1)+2):
        yield from partitions(length,row+(v,))


def replay(reserve,path,j,exit):
    # Retain only the guaranteed D stocks after the base experiment.
    D = Counter(G=1)
    D[exit] += 2
    if j is not None:
        D[j] += 1
    D.update(reserve*2)
    sites = set(reserve) | set(path)
    T = Counter({v:1 for v in sites if v != j})
    links = set(zip(path,path[1:])) | {(path[-1],exit),(exit,'r')}
    links |= {(v,'G') for v in sites} | {('G',v) for v in sites}
    links |= {('G','a'),('G','b')}

    def send(stock,v,w):
        assert (v,w) in links and stock[v] >= 2
        stock[v] -= 2
        stock[w] += 1

    def transfer(v):
        assert D[v] >= 2
        D[v] -= 2
        T[v] += 1

    transfer(exit)
    if path[0] == j:
        transfer(j)
        send(D,reserve[1],'G')
        send(D,'G',j)
        transfer(j)
        offset = 0
        case = 'vacant start'
    else:
        a,b = reserve
        assert b != j
        transfer(b)
        if b in path:
            offset = path.index(b)
            case = 'suffix'
        else:
            send(T,b,'G')
            send(D,a,'G')
            transfer('G')
            send(T,'G',path[0])
            offset = 0
            case = 'via G'
    for v,w in zip(path[offset:],path[offset+1:]+(exit,)):
        send(T,v,w)
    send(T,exit,'r')
    assert T['r'] == 1
    return case


def audit():
    stats = Counter()
    for row in partitions(5):
        stats['partitions'] += 1
        sites = set(row)
        for j in [None,*sorted(sites)]:
            # j=None denotes a residual T hole outside all donors.
            first = row.index(j) if j is not None else 0
            other = [i for i in range(5) if i!=first]
            second = max(other,key=lambda i:row[i]!=j)
            reserve = row[first],row[second]
            base = [row[i] for i in other if i!=second]
            assert len(base) == 3
            for start in set(base):
                remaining = sites-{start,j}
                # List all donor occurrences on the clean path. W denotes
                # an arbitrary clean transit chain compressed to one site.
                for m in range(len(remaining)+1):
                    for order in permutations(sorted(remaining),m):
                        path = (start,)+order+('W',)
                        for exit in 'abc':
                            stats[replay(reserve,path,j,exit)] += 1
    for holes in range(3):
        # c has a spare, holes counts residual T holes that are gateways.
        marks = {0,1,2,3} | set(range(4,4+holes))
        if holes<2:
            assert len(marks)<=5
            assert all(len(marks.intersection((gate,exit)))==2
                       for gate in marks-{0,1,2} for exit in range(3))
        else:
            for exit in 'ab':
                D = Counter(x=4,G=1)
                T = Counter(x=1)
                D['x'] -= 2
                T['x'] += 1
                T['x'] -= 2
                T['G'] += 1
                D['x'] -= 2
                D['G'] += 1
                D['G'] -= 2
                T['G'] += 1
                T['G'] -= 2
                T[exit] += 1
                assert min(D.values())>=0 and min(T.values())>=0
                assert T[exit]==1
        stats['gateway counts'] += 1
    return stats


if __name__ == '__main__':
    assert __debug__
    print(audit())
