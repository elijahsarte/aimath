"""OpenAI Codex. Combined conditional lower replay for the two antipodal branches."""
import argparse
import coefficient_three
import angular_sections
import angular_threshold
import quadratic_bridge
import section_cover
import section_one_close
from angular_sections import Q, WITNESS, STRIP_START, tiles, in_strip
from section_derivative_disk import LIFT
from section_double_zero import RAISED


def stronger_strip():
    # Some section-one anchor choices touch this strip. Recompute it
    # at their exact threshold, including the boundary.
    assert __debug__
    levels=angular_threshold.strips(STRIP_START,threshold=RAISED)
    assert len(levels)==73 and all(price>=RAISED for price,_,_ in levels)
    pieces=sorted((a,b) for _,a,b in levels)
    assert pieces[0][0]==Q('.05') and pieces[-1][1]==Q('.4')
    assert all(a<b for a,b in pieces)
    assert all(x[1]==y[0] for x,y in zip(pieces,pieces[1:]))
    print('Stronger strip passed',len(levels),RAISED,flush=True)


def earlier():
    assert __debug__
    target=WITNESS[0]
    assert target==Q('.448602291402') and target<RAISED<LIFT
    cells=tiles()
    interior=sorted(c for c in cells if not in_strip(c))
    assert len(cells)==len(set(cells))==1512 and len(interior)==1162
    assert len(interior[0::32])==len(interior[1::32])==37
    assert sum(i%32>=2 for i in range(len(interior)))==1088
    angular_threshold.run()
    angular_sections.section(0,32,audit_complement=True)
    quadratic_bridge.run()
    section_one_close.run()
    print('Earlier sections 0 and 1 and strip passed',target,STRIP_START,flush=True)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--part',choices=('earlier','remaining','strip','all'),default='all')
    args=parser.parse_args()
    coefficient_three.run()
    if args.part in ('all','strip'):
        stronger_strip()
    if args.part in ('all','earlier'):
        earlier()
    if args.part in ('all','remaining'):
        section_cover.run()
    if args.part=='all':
        print('Complete conditional angular and shifted comparison',WITNESS[0],LIFT,flush=True)
