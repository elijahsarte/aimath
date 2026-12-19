"""OpenAI Codex. Reprice the outer angular rectangles at the clipped split."""
from inverse_edge_alt import Q,rectangles,patch,NEW,json,part,repair,joined
from inverse_edge_focus import extra
from inverse_edge_zenith import added,NEW as ZENITH

S=Q('.452546653705')

def panels(p=None):
    assert __debug__
    prices=rectangles(split_value=S)
    for group in (patch(json.loads(NEW.read_text()),split_value=S),
                  part(S),repair(S),extra(S),added(json.loads(ZENITH.read_text()),S),
                  {} if p is None else joined(p,S)):
        assert group.keys()<=prices.keys()
        for c,v in group.items():
            prices[c]=max(prices[c],v)
    assert len(prices)==32
    for c,v in sorted(prices.items(),key=lambda x:x[1])[:10]:
        print(tuple(map(str,c)),float(v),flush=True)
    return prices

if __name__=='__main__':
    panels()
