"""Untrusted cutting-plane refinement for the remaining new-radius cells."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1';os.environ['OMP_NUM_THREADS']='1'
from discover_radius47 import *
from replay_radius47 import sparse
from scipy.optimize import linprog
from scipy.spatial import cKDTree
import pickle,json

def cut(task):
    k,extra,target=task;t,v=k;u,p=j.triple(t,v);ks=np.arange(2,j.N+1);z=np.array([complex(*map(float,a)) for a in u]);mom=np.array(list(map(float,p)))@(z[:,None]**ks);obj=float(R)**(ks+1)/(ks+1)*mom
    # Include original rotated samples and new neighboring active rows.
    extra=list(dict.fromkeys(tuple(r) for r in extra));A=[];B=[]
    for i in range(NBASE+len(extra)):
        kind,z,eta,rhs=selected_row(i,u,extra);zz=complex(*map(float,z))
        if kind=='sample':c=complex(*map(float,eta))*zz**ks
        else:c=np.zeros(len(ks),complex);c[0]=zz
        A.append(np.r_[c.real,-c.imag]);B.append(float(rhs))
    grid=80;xy=np.array([(i,l) for i in range(-72,73) for l in range(-72,73) if 0<i*i+l*l<=72**2]);zz=(xy[:,0]+1j*xy[:,1])/grid;rho=abs(zz);Z=zz[:,None]**ks;caps=1/(1-rho*rho)+1.36*rho**(j.N+1)*((j.N+3)-(j.N+2)*rho)/(1-rho)**2
    bounds=[(-float(j.coef_bound(int(k))),float(j.coef_bound(int(k)))) for k in ks]*2;scale=10000;best=None;seen=set(extra)
    for it in range(8):
        sol=linprog(scale*np.r_[obj.real,-obj.imag],A_ub=A,b_ub=B,bounds=bounds,method='highs-ds',options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9,'time_limit':4})
        if not sol.success:break
        dual=[[i,str(Q(round(-w/scale*10**16),10**16))] for i,w in enumerate(sol.ineqlin.marginals) if w<0];rr=sparse({'t':str(t),'v':str(v),'extra':extra,'dual':dual,'witness':'0','halfwidth':'0'});val=point_lower(rr,R)
        if best is None or val>best[1]:best=rr,val
        if val>=target:break
        f=1+Z@(sol.x[:len(ks)]+1j*sol.x[len(ks):]);viol=abs(f)-caps;ids=np.argsort(viol)[-160:];ids=ids[viol[ids]>1e-9]
        if not len(ids):break
        for ix in ids:
            angle=-np.angle(f[ix]);sgn=1
            if abs(angle)>np.pi/2:angle-=np.sign(angle)*np.pi;sgn=-1
            m=100000;nn=round(np.tan(angle/2)*m);a=sgn*(m*m-nn*nn);b=sgn*2*m*nn;d=m*m+nn*nn;i,l=map(int,xy[ix]);row=(i,l,a,b,d,grid)
            if row in seen:continue
            seen.add(row);extra.append(row);ph=complex(a,b)/d;c=ph*Z[ix];A.append(np.r_[c.real,-c.imag]);B.append(float(caps[ix]-ph.real))
    return best

def run():
    C,D,V,S=pickle.load(open('radiuscover47_discovery.pkl','rb'));raw={key(r):sparse(r) for r in read('radius_duals47.json')};old=old_records();old.update(raw);keys=list(old);tree=cKDTree(np.array([list(map(float,k)) for k in keys]));bad=[c for v,c in S if v<T]
    todo=sorted({k for c in bad for k in corners(c) if V[k]<Q('.452') and k[0]>Q('.03')})
    print('targeted',len(todo),flush=True)
    def tasks():
        for k in todo:
            _,ids=tree.query(list(map(float,k)),k=7);ext=[]
            for i in ids:
                r=old[keys[int(i)]];ext.extend(r['extra'][i-NBASE] for i,w in r['dual'] if i>=NBASE and Q(w)>0)
            yield k,ext,Q('.454')
    with ProcessPoolExecutor(max_workers=4) as pool:
        for k,ans in zip(todo,pool.map(cut,tasks())):
            if ans and ans[1]>V[k]:raw[k]=ans[0];V[k]=ans[1];print('improved',tuple(map(str,k)),float(V[k]),flush=True)
    # Subdivide any remaining weak cells, first try exact analytic bounds or
    # adjacent known corner samples. No new lower bound is asserted by discovery.
    parents=[];children=[]
    for cycle in range(3):
        S=sorted((cell_lower(c,V),c) for c in C);bad=[c for v,c in S if v<T]
        print('remaining',cycle,len(bad),[(float(v),tuple(map(str,c))) for v,c in S[:8]],flush=True)
        if not bad:break
        trial=[]
        for c in bad:
            a,b,d,e=c
            if curvature(c,0)*(b-a)**2>=curvature(c,1)*(e-d)**2:
                m=(a+b)/2;cc=[(a,m,d,e),(m,b,d,e)]
            else:m=(d+e)/2;cc=[(a,b,d,m),(a,b,m,e)]
            trial.append((c,cc))
        todo2=sorted({k for _,cc in trial for c in cc for k in corners(c) if k not in V});print('new corners',len(todo2),flush=True)
        for k in todo2:V[k]=analytic(k)
        old.update(raw);keys=list(old);tree=cKDTree(np.array([list(map(float,k)) for k in keys]));todo2=[k for k in todo2 if V[k]<Q('.44856')]
        def tasks2():
            for k in todo2:
                _,ids=tree.query(list(map(float,k)),k=5);ext=[]
                for i in ids:
                    r=old[keys[int(i)]];ext.extend(r['extra'][i-NBASE] for i,w in r['dual'] if i>=NBASE and Q(w)>0)
                yield k,ext,Q('.44856') if k[0]<Q('.03') else Q('.454')
        with ProcessPoolExecutor(max_workers=4) as pool:
            for k,ans in zip(todo2,pool.map(cut,tasks2())):
                if ans and ans[1]>V[k]:raw[k]=ans[0];V[k]=ans[1];print('new',tuple(map(str,k)),float(V[k]),flush=True)
        for p,cc in trial:
            if min(cell_lower(c,V) for c in cc)>cell_lower(p,V):
                C.remove(p);C.extend(cc)
                if p in children:children.remove(p)
                else:parents.append(p)
                children.extend(cc)
    S=sorted((cell_lower(c,V),c) for c in C);print('final minima',[(float(v),tuple(map(str,c))) for v,c in S[:12]],flush=True)
    pickle.dump((C,D,V,S,parents,children),open('radiusrefine47_discovery.pkl','wb'))
    keys={k for c in C for k in corners(c)};json.dump([r for k,r in raw.items() if k in keys],open('radius_refined47.json','w'),separators=(',',':'))
if __name__=='__main__':run()
