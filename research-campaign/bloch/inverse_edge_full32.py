"""OpenAI Codex. Reprice all 32 external rectangles at the extended-chain split."""
from inverse_edge_chain import LEVEL as SPLIT,check as shifted
from inverse_edge_five import Q,interior,advance,extend
from inverse_edge_peak import rectangles,patch,NEW,json,SPLIT as PREVIOUS

LEVEL=Q('.4519')


def outer():
    assert __debug__ and PREVIOUS<LEVEL<SPLIT
    shifted()
    floors=rectangles(split_value=SPLIT)
    replacements=patch(json.loads(NEW.read_text()),split_value=SPLIT)
    assert len(replacements)==3 and replacements.keys()<=floors.keys()
    floors.update(replacements)
    assert len(floors)==32
    print('outer minimum',float(min(floors.values())),min(floors,key=floors.get),flush=True)
    assert min(floors.values())>LEVEL


def check():
    assert LEVEL<=Q('.452')
    extend(advance(interior()))
    outer()
    print('joint conditional',LEVEL,'antipodal threshold',SPLIT,flush=True)


if __name__=='__main__':
    check()
