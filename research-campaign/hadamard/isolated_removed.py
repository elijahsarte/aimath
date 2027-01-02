"""OpenAI Codex. Count recursion output sizes at the excluded profile 14 lists."""
from isolated_leaves import groups,ok,Counter
from fixed30 import assignments,checkrow,size,groups as cells

def run():
    counts=Counter()
    for i,exc,o,dual,graphs,leaf,labels,row in groups():
        if i!=14 or not dual:continue
        if any(ok(exc,o,w,A,leaf)for w in dual for A in graphs):
            counts['kept']+=1
            continue
        counts['removed']+=1
        for fixed in assignments(labels,row):
            degree=checkrow(labels,row,fixed)
            counts['assignments']+=1
            counts['outputs']+=size(cells(fixed,degree)[0])
    print(counts)
    assert counts['kept']==3497 and counts['removed']==374

if __name__=='__main__':run()
