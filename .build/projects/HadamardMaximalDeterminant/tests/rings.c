/* Enumerate maximal rotations of weighted words, including both orientations.
   Link without a runtime. All products use signed 128-bit intermediates. */
typedef long long I;
typedef __int128 Z;
typedef struct { I a,b; } Pair;
typedef struct { I seen,bad,best,d,e,word[23]; } Result;
typedef struct { Pair *v; I *off; Result *out; int word[23],size[276]; } Scan;
typedef struct { Z d,e,r,t,w; } State;

static State path(Scan *s,int i,int end,int step) {
    State p={1,0,0,0,0};
    for (;i!=end;i+=step) {
        Pair m=s->v[s->word[i]];
        Z a=m.a,b=m.b;
        p=(State){p.d*a-p.r*b,p.e*a+(p.d-2*p.t-p.w)*b,
                  p.d*b,(p.d-p.t)*b,p.e*b};
        if (p.d<=0) break;
        if (p.e<=0 || p.e>=((Z)1<<63)) return (State){1,-1};
    }
    return p;
}

/* Positive exact quotient known to fit a signed word. */
static I quotient(Z num,I den) {
    if (num<=0 || num>=((Z)den<<63)) return -1;
#if defined(__x86_64__)
    unsigned long long q,r;
    __asm__("divq %4" : "=a"(q),"=d"(r)
            : "a"((I)num),"d"((I)(num>>64)),"r"(den) : "cc");
    return r ? -1 : (I)q;
#else
    return num%den ? -1 : num/den;
#endif
}

static int close_cycle(Scan *s,int n,int l) {
    Result *res=s->out+24*n+l;
    ++res->seen;
    State p=path(s,1,l,1);
    if (p.d<=0) { ++res->bad; return 0; }
    State q=path(s,l-1,0,-1);
    if (p.e<0 || p.e!=q.e || p.d!=q.d) return 1;
    Z cross=-1;
    for(int i=1;i<l;i++) cross*=-s->v[s->word[i]].b;
    Z r=p.r+q.r+2*cross,t=p.t+q.t;
    Pair m=s->v[s->word[0]];
    Z d=p.d*m.a-r*m.b;
    if (d<=0) { ++res->bad; return 0; }
    Z delta=p.d-t;
    if (r<=0 || delta<=-((Z)1<<62) || delta>=((Z)1<<62)) return 2;
    Z bound=32;
    for(int i=s->size[s->word[0]];i<23;i++) bound*=6;
    Z square=delta*delta;
    if (delta < -bound || delta > bound) return 3;
    Z term=square*m.b;
    Z e=quotient(p.e*d+term,p.d);
    if (e<=0) return 4;
    Pair *chain=s->v+s->off[n];
    int k=0;
    while(k<n && chain[k].a<d) ++k;
    if(k==n) return 5;
    Z x=chain[k].a,y=chain[k].b;
    Z u=k?chain[k-1].a:0,v=k?chain[k-1].b:0;
    if ((x-u)*e<(x-d)*v+(d-u)*y) return 6;
    if (4*d-e>res->best) {
        res->best=4*d-e; res->d=d; res->e=e;
        for(int i=0;i<l;i++) res->word[i]=s->word[i];
    }
    return 0;
}

static int generate(Scan *s,int n,int l,int period) {
    if(l>=6 && l%period==0) {
        int err=close_cycle(s,n,l);
        if(err) return err;
    }
    int top=s->word[l-period];
    if(top>=s->off[24-n]) top=s->off[24-n]-1;
    for(int j=top;j>=0;j--) {
        s->word[l]=j;
        int err=generate(s,n+s->size[j],l+1,
                         j==s->word[l-period]?period:l+1);
        if(err) return err;
    }
    return 0;
}
#ifdef _WIN32
__declspec(dllexport)
#endif
int rings(Pair *v,I *off,Result *out) {
    Scan s;
    s.v=v; s.off=off; s.out=out;
    for(int i=1;i<=23;i++) for(int j=off[i];j<off[i+1];j++) {
        s.size[j]=i;
        s.word[0]=j;
        int err=generate(&s,i,1,1);
        if(err) return err;
    }
    return 0;
}
#ifdef _WIN32
int DllMainCRTStartup(void *module, unsigned reason, void *reserved) { return 1; }
#endif
