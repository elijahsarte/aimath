"""Untrusted sparse active-row LP search at R=.590."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1';os.environ['OMP_NUM_THREADS']='1'
from radius_cover47 import *
from radius_dual47 import selected_row
from rotate42 import rotated_rows
import numpy as np,json,pickle
from scipy.optimize import linprog
from scipy.spatial import cKDTree
import joint18 as j
NBASE=6*len(read('radial_dual17.json')['rows'])+12

def solve(task):
    k,extra,indices,near=task;t,v=k;u,p=j.triple(t,v)
    # Search with a short system first. Verify the entire degree 100 system, including tail.
    best=None
    for end in (41,65,101):
        ks=np.arange(2,end);z=np.array([complex(*map(float,a)) for a in u]);mom=np.array(list(map(float,p)))@(z[:,None]**ks);obj=float(R)**(ks+1)/(ks+1)*mom
        A=[];B=[]
        for i in indices:
            kind,z,eta,rhs=selected_row(i,u,extra);zz=complex(*map(float,z))
            if kind=='sample':c=complex(*map(float,eta))*zz**ks
            else:c=np.zeros(len(ks),complex);c[0]=zz
            A.append(np.r_[c.real,-c.imag]);B.append(float(rhs))
        bounds=[(-float(j.coef_bound(int(k))),float(j.coef_bound(int(k)))) for k in ks]*2
        scale=10000
        sol=linprog(scale*np.r_[obj.real,-obj.imag],A_ub=A,b_ub=B,bounds=bounds,method='highs-ds',options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9,'time_limit':2})
        if not sol.success:continue
        dual=[[int(i),str(Q(round(-w/scale*10**16),10**16))] for i,w in zip(indices,sol.ineqlin.marginals) if w<0]
        rr={'t':str(t),'v':str(v),'extra':extra,'dual':dual,'witness':'0','halfwidth':'0'};val=point_lower(rr,R)
        if best is None or val>best[1]:best=rr,val
        if val>=Q('.448552') and not near:break
        if val>=Q('.448553'):break
    return best

def run():
    G,L,red,_,_=prepare();cells=[c for g in G for c in g]+L;keys=sorted({k for c in cells for k in corners(c)})
    old=old_records();oldkeys=list(old);tree=cKDTree(np.array([list(map(float,k)) for k in oldkeys]));anti_rec=next(x['record'] for x in read('radius_frontier47.json') if Q(x['radius'])==R)
    # Reuse all old duals as valid (though weaker) at the changed radius.
    with ProcessPoolExecutor(max_workers=4) as pool:
        existing=list(set(keys)&set(old));vals=dict(zip(existing,pool.map(check_record,[old[k] for k in existing],chunksize=8)))
        analytic_vals=dict(zip(keys,pool.map(analytic,keys,chunksize=8)))
    vals={k:max(vals.get(k,Q(-1)),analytic_vals[k]) for k in keys}
    # Each replayed old record is referenced by key; save new records only.
    def scores():return sorted((cell_lower(c,vals),c) for c in cells)
    result=scores();print('initial',len(keys),len(existing),len([x for x in result if x[0]<T]),flush=True)
    todo=sorted({k for v,c in result if v<T for k in corners(c) if k[0] and k[1]!=1 and vals[k]<Q('.4495')},key=lambda k:vals[k])
    print('tasks',len(todo),flush=True)
    def tasks():
        for k in todo:
            _,ids=tree.query(list(map(float,k)),k=3);near=vals[k]<Q('.4486') and (k[1]>Q('.97') or k[0]<Q('.03'))
            base=set(range(NBASE-12,NBASE));extra=[]
            for idx in ids:
                r=old[oldkeys[int(idx)]]
                for i,w in r['dual']:
                    if not Q(w):continue
                    if i<NBASE:base.add(i)
                    else:extra.append(tuple(r['extra'][i-NBASE]))
            if near:extra+=rotated_rows(k,anti_rec)
            extra=list(dict.fromkeys(extra));yield k,extra,sorted(base)+list(range(NBASE,NBASE+len(extra))),near
    new={}
    with ProcessPoolExecutor(max_workers=4) as pool:
        for idx,(k,ans) in enumerate(zip(todo,pool.map(solve,tasks(),chunksize=1))):
            if ans and ans[1]>vals[k]:new[k]=ans[0];vals[k]=ans[1]
            if idx%25==0:
                print('solved',idx,len(new),'last',tuple(map(str,k)),float(vals[k]),flush=True)
                json.dump(list(new.values()),open('radius_duals47.json','w'),separators=(',',':'))
    json.dump(list(new.values()),open('radius_duals47.json','w'),separators=(',',':'))
    result=scores();print('weakest',[(float(v),tuple(map(str,c))) for v,c in result[:12]],flush=True);print('pass counts',[(float(t),sum(v>=t for v,c in result)) for t in map(Q,['.44853825','.44854','.448545','.448548','.44855'])],flush=True)
    pickle.dump((cells,red,vals,result),open('radiuscover47_discovery.pkl','wb'))
if __name__=='__main__':run()
