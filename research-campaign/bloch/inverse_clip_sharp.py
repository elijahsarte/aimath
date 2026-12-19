"""OpenAI Codex. Use the sharper Hermite band certificate at the shifted split."""
from inverse_edge_velocity import sharper_rectangles
from inverse_clip_panels import Q,patch,NEW,json,part,repair,extra,added,ZENITH
from inverse_clip_join import check
from inverse_clip_blend import blend

TARGET=Q('.45275855')

def exterior():
    t=TARGET
    prices=sharper_rectangles(split_value=t)
    for group in (patch(json.loads(NEW.read_text()),split_value=t),
                  part(t),repair(t),extra(t),added(json.loads(ZENITH.read_text()),t),
                  check(),blend({},t)):
        assert group.keys()<=prices.keys()
        for c,v in group.items():
            prices[c]=max(prices[c],v)
    assert len(prices)==32
    for c,v in sorted(prices.items(),key=lambda x:x[1])[:10]:
        print(tuple(map(str,c)),float(v),flush=True)
    return prices

if __name__=='__main__':
    assert __debug__
    floors=exterior()
    assert min(floors.values())>Q('.45257412')
    assert min(floors,key=floors.get)==(Q(2,5),Q(17,40),Q(9,10),Q(19,20))
