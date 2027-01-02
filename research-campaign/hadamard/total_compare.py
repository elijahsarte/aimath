"""OpenAI Codex. Intersect column total and isolated leaf screens."""
from corner_total import valid,records,Counter
from corner_leaves import test
from isolated_leaves import ok

def run():
    hist=Counter()
    for i,exc,o,dual,graphs,leaf,h,lo,hi in records():
        if not dual:continue
        hist[i,'before']+=1
        if any(valid(exc,o,w,A,leaf,h,lo,hi)for A in graphs for w in dual):
            hist[i,'after']+=1
        else:
            previous=test if i==9 else ok
            if any(previous(exc,o,w,A,leaf)for w in dual for A in graphs):
                hist[i,'new']+=1
    assert hist[9,'after']==16453 and hist[14,'after']==3447
    print(hist)

if __name__=='__main__':run()
