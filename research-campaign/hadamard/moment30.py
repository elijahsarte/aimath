"""OpenAI Codex. Opposite-axis profile diagnostics in the 30-edge case."""
from check_even import inputs,contents,options,Counter,json

def run():
    data=list(inputs(30))
    stats=Counter()
    seen=set()
    for i,L,rows in json.loads(contents(30)):
        if i not in (9,14):continue
        r,K,b,vs=data[i]
        opt=list(options(r,K,vs,L,30))
        shapes=set((max(d for d,u in w),sum(d==4 for d,u in w)) for w in opt)
        stats[i,tuple(sorted(shapes))]+=len(rows)
        seen.update((i,w) for w in opt)
    print(stats,len(seen))
    for i,w in sorted(seen)[:10]:
        print(i,Counter(w))

if __name__=='__main__':run()
