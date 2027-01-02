exec(open('.opt38.py').read().split('if __name__')[0])
rows0=rows
extra=[.92,.77,.73,.135,.12,.105,.1,.095,.09,.085,.075,.07,.065,.06]
rows=sorted([(float(t),float(R),float(L)) for t,R,L in rows0]+[(t,sqrt(1/t**2+2)+.00001,0) for t in extra],reverse=True)
if __name__=='__main__':
    aa=[calc(i/100) for i in range(125,201)]
    ll=list(map(max,zip(*aa)))
    print(list(zip(rows,ll)))
    for sl in (.49,.491,.492):
        print(quality(ll,sl))
        print(sorted([(max(quality(l,sl)),i+125) for i,l in enumerate(aa)],reverse=True)[:10])
