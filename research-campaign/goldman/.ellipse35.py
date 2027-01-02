from separated_sixteen import rows
exec(open(".polar35.py").read().split('exec(s)')[0])
s=s.replace('    val=max','    R=min(2/t,rr[t])\n    val=max')
exec(s)
rr={float(t):float(r) for t,r,l in rows}
T=tuple(rr)
cuts=(0,.044,.122,.17,.24,.322,.43,.535,.63,.72,.79,.83,.86,.88,.905,.93)
if __name__=='__main__':
 for a in (1.4,1.6,1.5,1.3,1.7,1.8,2,1.2):
    print(a,LP(a,4,.495,.495,u=.69,n=44,T=T,cuts=cuts),flush=True)
