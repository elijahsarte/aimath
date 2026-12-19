"""OpenAI Codex. Order-14 profile 34444 historical census with coverage checks."""
from fourteen_census import count,low_catalog
from pathlib import Path
import sys

DS=(3,4,4,4,4)
ROWS={
    0:(188,59229371396160,7173517,443254523,12,100),
    1:(1174,108845696020320,77243341,790523484,31,972),
    2:(1620,91423085581800,129129136,725689542,3,1515),
    3:(335,38578873207140,19043491,395122044,4,238),
    4:(626,137087683983600,48590647,984547500,18,110),
    5:(959,57435028922880,80707854,510124425,18,318),
    6:(149,19016730074160,6937292,221223634,72,10),
}
EXPECTED=(7173517,77243341,129129136,19043491,48590647,80707854,6937292)

def check(*logs):
    catalog=list(low_catalog(DS,14))
    assert set(ROWS)==set(range(7))
    assert len(catalog)==len(EXPECTED)==7
    census=[count(DS,item[0],14) for item in catalog]
    assert tuple(r for _,r in census)==EXPECTED
    for i,(blocks,labels,reps,graphs,bad,miss) in ROWS.items():
        assert 0<=i<7 and census[i]==(labels,reps)
        assert 0<blocks<=reps<=graphs<=labels and 0<=bad<=graphs and 0<=miss<=reps
    if logs:
        got={}
        for log in logs:
            for line in Path(log).read_text().splitlines():
                if not line.startswith('PASS '):continue
                assert line.startswith('PASS '+str(DS)+' ')
                i,*row=map(int,line.split(') ')[1].split())
                assert 0<=i<7 and tuple(row[1:3])==census[i]
                assert got.setdefault(i,tuple(row))==tuple(row)
        assert got==ROWS
    totals=tuple(map(sum,zip(*ROWS.values())))
    assert totals==(5051,511616469186060,368825278,4070485152,158,3263)
    print('recorded',len(ROWS),tuple(map(sum,zip(*ROWS.values()))))
    print('orbits expected',sum(EXPECTED),'unrecorded',sorted(set(range(7))-ROWS.keys()))

if __name__=='__main__':
    assert __debug__
    check(*sys.argv[1:])
