from separated_sixteen import rows
exec(open(".polar35.py").read().split('exec(s)')[0])
s=s.replace('    val=max','    R=min(2/t,rr[t])\n    val=max')
exec(s)
rr={float(t):float(r) for t,r,l in rows}
T=tuple(rr)
cuts=(0,.044,.122,.17,.24,.322,.43,.535,.63,.72,.79,.83,.86,.88,.905,.93)
if __name__=='__main__':
 for a in [i/10 for i in range(20,-1,-1)]:
    print(a,LP(a,4,.492,.492,u=.69,n=72,T=T,cuts=cuts),flush=True)
