/* Exact depth-first path scan. Input rows are (det, response numerator),
   grouped by order using zero-based offsets. */
#define INT64_MAX 9223372036854775807LL
typedef __int128 Z;
typedef long long I;
typedef struct { I a,b; } Pair;
typedef struct { Z d,e,r,t,w; } State;
typedef struct { I seen,bad,best,word[23]; } Result;
typedef struct { Pair *v; I *off; Result *out; I word[23]; } Scan;

static int check(Scan *s, int n, int l, State p) {
    for (int i=1; i<=23-n; ++i) {
        Pair *chain=s->v+s->off[n+i];
        Result *res=s->out+24*(n+i)+l+1;
        for (int j=s->off[i]; j<s->off[i+1]; ++j) {
            Z a=s->v[j].a, b=s->v[j].b;
            Z d=p.d*a-p.r*b;
            res->seen++;
            if (d<=0) { res->bad++; continue; }
            Z e=p.e*a+(p.d-2*p.t-p.w)*b;
            if (d>INT64_MAX || e<=0 || e>INT64_MAX) return 1;
            s->word[l]=j;
            if (l>=6) {
                int k=0;
                while (k<n+i && chain[k].a<d) ++k;
                if (k==n+i) return 2;
                Z x=chain[k].a, y=chain[k].b;
                if ((x*e-d*y)<0 && !k) return 3;
                if (k) {
                    Z u=chain[k-1].a,v=chain[k-1].b;
                    if ((x-u)*e<(x-d)*v+(d-u)*y) return 4;
                }
                if (4*d-e>res->best) {
                    res->best=4*d-e;
                    for(int h=0;h<=l;++h) res->word[h]=s->word[h];
                }
            }
            if(n+i<23) {
                State q={d,e,p.d*b,(p.d-p.t)*b,p.e*b};
                int err=check(s,n+i,l+1,q);
                if(err) return err;
            }
        }
    }
    return 0;
}
#ifdef _WIN32
__declspec(dllexport)
#endif
int paths(Pair *v,I *off,Result *out) {
    Scan s={v,off,out,{0}};
    return check(&s,0,0,(State){1,0,0,0,0});
}
#ifdef _WIN32
int DllMainCRTStartup(void *module, unsigned reason, void *reserved) { return 1; }
#endif
