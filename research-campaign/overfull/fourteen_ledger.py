"""OpenAI Codex. Reconcile the order-14 historical replay ledger with Burnside."""
from fourteen_census import profile,remaining,profiles
from four_ledger import ROWS as FOUR
from five_ledger import ROWS as FIVE
from six_ledger import ROWS as SIX

# Historical orbit counts recorded in progress.md, excluding the final three.
PRIOR={
    '3333344':0,'33444444':0,'3334444':37,'333344':740785,'33333':1198594,
    '2244':2053660,'244444':3845637,'3333':16348892,'223':5040150,
    '2334':42096465,'23444':15676829,'333':39214484,'334444':34246583,
    '4444':104301347,'44444444':1767994,'3444444':8100151,'33344':115522433,
}

def check():
    rows=remaining()
    assert len(list(profiles(5,14)))==34 and len(rows)==20
    ledger=PRIOR|{'3344':sum(r[2] for r in FOUR),
                  '444444':sum(r[2] for r in SIX.values()),
                  '34444':sum(r[2] for r in FIVE.values())}
    totals=[]
    unpaid=0
    for ds in rows:
        name=''.join(map(str,ds))
        record=profile(ds,14)
        done=ledger.pop(name)
        missing=record[-1]-done
        assert missing>=0
        if name!='34444' or len(FIVE)==7:
            assert missing==0,(name,missing)
        unpaid+=missing
        totals.append(record)
        print(name,*record,'unrecorded',missing,flush=True)
    assert not ledger and tuple(map(sum,zip(*totals)))==(206,95,23786063335934200,1583214998)
    print('historical orbit coverage',1583214998-unpaid,'of',1583214998,flush=True)

if __name__=='__main__':
    assert __debug__
    check()
