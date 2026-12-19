"""OpenAI Codex. Cross-check completed order-14 six-low strata against Burnside."""
from fourteen_census import count,low_catalog
from pathlib import Path
import sys

DS=(4,)*6
# idx: blocks, labels, orbits, configurations, weighted overfull, fallbacks
ROWS={
    0: (19, 213475649100, 8657, 10187835, 90, 1),
    1: (910, 3732752520000, 2033453, 138581050, 12, 1),
    2: (6774, 9074353163400, 19453138, 322275875, 3, 16),
    3: (2116, 7234409013300, 5418849, 273933036, 30, 3),
    4: (7334, 13682962353200, 21893961, 464516788, 2, 1),
    5: (21252, 10949305566360, 69199918, 392172729, 40, 9),
    6: (3447, 5741427238260, 9449143, 227383869, 84, 8),
    7: (31562, 16593091154640, 105517314, 565701837, 1, 93),
    8: (6592, 8734121756640, 19436960, 322455341, 5, 3),
    9: (32471, 8734121756640, 109738849, 322455341, 2, 80),
    10: (3102, 3470309992800, 8787822, 144251300, 0, 0),
    11: (4212, 25173910221600, 13443286, 822160560, 0, 1),
    12: (24610, 13297445283920, 84036023, 464405668, 12, 5),
    13: (3270, 5297248850880, 8750293, 202675076, 42, 6),
    14: (12748, 13297445283920, 42351449, 464405668, 1, 12),
    15: (4358, 5297248850880, 11856283, 202675076, 2, 4),
    16: (424, 1723129380000, 687544, 72271470, 0, 0),
    17: (20758, 5297248850880, 66631542, 202675076, 2, 2),
    18: (1577, 1723129380000, 3650408, 72271470, 0, 0),
}

def check(*logs):
    catalog=list(low_catalog(DS,14))
    assert len(catalog)==19
    assert set(ROWS)==set(range(19))
    assert sum(row[2] for row in ROWS.values())==602344892
    for i,(blocks,labels,reps,graphs,bad,miss) in ROWS.items():
        assert 0<=i<len(catalog)
        assert (labels,reps)==count(DS,catalog[i][0],14)
        assert 0<blocks<=reps<=graphs<=labels and 0<=bad<=graphs and 0<=miss<=reps
    if logs:
        got={}
        for line in (line for log in logs for line in Path(log).read_text().splitlines()):
            if line.startswith('PASS '):
                assert line.startswith('PASS '+str(DS)+' ')
                i,*fields=map(int,line.split(') ')[1].split())
                assert i not in got or got[i]==tuple(fields)
                got[i]=tuple(fields)
        assert got==ROWS
    print('historical totals',len(ROWS),tuple(map(sum,zip(*ROWS.values()))))
    print('remaining',sorted(set(range(len(catalog)))-ROWS.keys()))

if __name__=='__main__':
    assert __debug__
    check(*sys.argv[1:])
