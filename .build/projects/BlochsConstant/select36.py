"""Select the strongest fully covered target using exact replay of current records."""
from cover35 import *
from rotated28 import cell_lower
from adaptive_cover19 import split
from adaptive_cover22 import atomic_write

def records36():
    rs,_=frontier()
    for rev in (28,29,30,31,32,34,35):
        rs+=read(f'joint_{"extension" if rev==28 else "refinement"}{rev}.json')['records']
    old={key(r):r for r in rs};assert len(old)==len(rs)
    for rev in (31,32):
        for rec in read(f'joint_refinement{rev}.json')['replacements']:
            k=key(rec);assert k in old;old[k]=rec
    return old

def main():
    g,h,l,r,s,n,a,b=prepare();old=records36();extra={key(z):z for z in read('probe36_records.json')}; allr={**old,**extra}
    keys=sorted({k for group in g for c in group for k in corners(c)}|set(extra)|{k for c in h for k in corners(c) if k in allr})
    with ProcessPoolExecutor(max_workers=4) as ex:vals=dict(zip(keys,ex.map(point_lower,(allr[k] for k in keys),chunksize=8)))
    cache={}
    def get(k):
        if k not in vals and k in allr:vals[k]=point_lower(allr[k])
        return k in vals
    def lower(i,c):
        if (i,c) not in cache:cache[i,c]=(original if i<2 else curved if i<7 else rotated)(c,vals)
        return cache[i,c]
    def visit(c,dep,T):
        if a-odd_constant31()*(1-s_floor(c))>=T:return [],[c],[]
        ks=corners(c)
        if all(get(k) for k in ks):
            if lower(99,c)>=T:return [c],[],[]
            if dep and min(vals[k] for k in ks)>=T:
                good=[];band=[];bad=[]
                for cc in split(c):
                    x,y,z=visit(cc,dep-1,T);good+=x;band+=y;bad+=z
                return good,band,bad
        return [],[],[c]
    for T in map(Q,['.4485140','.44851398','.44851396','.44851394','.44851393','.44851392','.44851391','.448513905','.448513903']):
        keep=[];parents=[]
        for i,group in enumerate(g):
            strong=[c for c in group if lower(i,c)>=T];keep.append(strong);parents += [c for c in group if c not in set(strong)]
        parents+=h;good=[];band=[];bad=[]
        for c in parents:
            x,y,z=visit(c,5,T);good+=x;band+=y;bad+=z
        print('target',float(T),'parents',len(parents),'new leaves',len(good),'remaining',len(bad),flush=True)
        if bad:continue
        used={k for group in keep+[good] for c in group for k in corners(c)}
        d={'target':str(T),'keep':[[list(map(str,c)) for c in group] for group in keep],'parents':[list(map(str,c)) for c in parents],'cells':[list(map(str,c)) for c in good],'band':[list(map(str,c)) for c in band],'uncovered':[],'records':[extra[k] for k in sorted(used-set(old))],'replacements':[]}
        atomic_write(ROOT/'joint_refinement36.json',d);print('SELECTED',T,'new records',len(d['records']),flush=True);break
if __name__=='__main__':main()
