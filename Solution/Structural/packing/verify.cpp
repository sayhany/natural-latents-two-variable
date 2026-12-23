// Independent block-price verifier. See README for the proof.
// The tree is generated here. No paths or minima from another verifier are used.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <limits>
#include <numeric>
#include <vector>
#ifdef NDEBUG
#error Assertions are required for verification
#endif
using namespace std;
using I = int64_t;
using Wide = __int128_t;
constexpr int N = 30, K = N*N, B = 52;
constexpr I S = I(1)<<B;
I Afee,Bfee;
I P[K], G[K];
int distanceOf(int z) {
    int d = abs(z/N - z%N);
    return min(d, N-d);
}
void read_data() {
    int n,r; cin>>n>>r>>Afee>>Bfee;
    assert(cin && n==N && r==12 && Afee>0 && Bfee>0 && Afee<S/4 && Bfee<S/4);
    I p[12],g[12];
    for(auto &v : p)cin>>v;
    for(auto &v : g)cin>>v;
    assert(cin);
    I total=0;
    for(int z=0;z<K;++z){
        int d=distanceOf(z);
        if(d>=r)continue;
        P[z]=p[d];G[z]=g[d];
        assert(P[z]>0&&P[z]<=S/N&&0<G[z]&&G[z]<=S/8);
        total+=P[z];
    }
    assert(total==S-16);
}

// Fixed point logarithms, absolute error < 100 at scale S.
// Table for log(i/4096) by the odd power series with 8 guard bits.
constexpr int L=12, T=1<<L;
I tab[T+1];
void init_table() {
    constexpr I D=I(1)<<60;
    for(I i=T;i<=2*T;++i) {
        I z=Wide(i-T)*D/(i+T), z2=Wide(z)*z/D, v=z, sum=0;
        for(int j=1;j<=43;j+=2) {
            sum+=v/j;
            v=Wide(v)*z2/D;
        }
        tab[i-T]=sum/128;
    }
}
inline I log_grid(I m) {
    assert(m>0 && m<=S);
    int s=__builtin_clzll(m)-(63-B);
    I x=m<<s, q=x>>(B-L);
    I u=((x-(q<<(B-L)))<<L)/q;
    I u2=Wide(u)*u/S, u3=Wide(u2)*u/S;
    return tab[q-T]-s*tab[T]+u-u2/2+u3/3;
}
inline I entropy(I m) {
    return m ? I(Wide(-m)*log_grid(m)/S) : 0;
}
using Mask=array<int8_t,K>;  // 1 forced in, -1 forced out, 0 free
using Price=array<double,K>;
struct Edges {
    int n=0, id[N];
    I mass=0; // forced in
    void push(int z) { assert(n<N); id[n++]=z; }
};
struct Node {
    Edges side[2*N];
    int free_id[K], nf=0;
    I mass=0, paid=0;
    explicit Node(const Mask &mask) {
        for(int z=0;z<K;++z) {
            int i=z/N,j=N+z%N;
            if(mask[z]==1) {
                side[i].mass+=P[z]; side[j].mass+=P[z];
                mass+=P[z]; paid+=G[z];
            } else if(!mask[z] && P[z]) {
                side[i].push(z); side[j].push(z); free_id[nf++]=z;
            }
        }
    }
};

// For each endpoint minimize 2 h(total) minus its proposed linear prices.
// Fractional fill in decreasing price per unit mass. Concavity on each
// segment makes the prefix list sufficient, even for indivisible cells.
I local_min(const Edges& es, const I *bid) {
    int perm[N];
    copy_n(es.id,es.n,perm);
    sort(perm,perm+es.n,[&](int a,int b){
        return Wide(bid[a])*P[b]>Wide(bid[b])*P[a];
    });
    I m=es.mass, t=0, best=2*entropy(m);
    for(int j=0;j<es.n;++j) {
        int z=perm[j];
        t+=bid[z]; m+=P[z];
        best=min(best,2*entropy(m)-t);
    }
    return best;
}

// Certify c(U) - sum G >= slope*m + intercept on the entire subcube.
// The tangent uses log(t/S). Bid sorting is separate for each row and column.
struct Tangent { I t, slope, intercept; };
struct Stats {
    long long nodes=0,certs=0,trivial=0,sweeps=0,tests=0,fail=0,depth=0;
    I minmargin=numeric_limits<I>::max();
} stats;
bool certified(const Node& a,const Price& x,const Price& y,Tangent L,Tangent R) {
    ++stats.tests;
    if(L.slope!=3*Bfee || L.intercept!=-Bfee) return false;
    if(R.intercept < 0 || R.intercept>Afee || R.slope < -4*Afee || R.slope>3*Bfee ||
        Wide(R.intercept)*(4*Afee+3*Bfee)<Wide(Afee)*(3*Bfee-R.slope))return false;
    I row[K],col[K];
    for(int j=0;j<a.nf;++j) {
        int z=a.free_id[j];
        if(!(abs(x[z])<=0.2 && abs(y[z])<=0.2)) return false;
        row[z]=I(x[z]*S); col[z]=I(y[z]*S);
    }
    I v=-a.paid;
    for(int j=0;j<2*N;++j)
        v+=local_min(a.side[j],j<N ? row:col);
    I best=numeric_limits<I>::max();
    for(Tangent t : {L,R}) {
        if(t.t<1||t.t>S) return false;
        I d=log_grid(t.t)+S-t.slope;
        I bound=v+I(Wide(a.mass)*d/S)-t.t-t.intercept;
        for(int j=0;j<a.nf;++j) {
            int z=a.free_id[j];
            bound+=min<I>(0,row[z]+col[z]-G[z]+I(Wide(P[z])*d/S));
        }
        best=min(best,bound);
    }
    constexpr I tol=15000;
    if(best<=tol) return false;
    ++stats.certs;
    stats.minmargin=min(stats.minmargin,best-tol);
    return true;
}


// Untrusted search by alternating weighted projection.  Each step finds
// the lower hull of prefix sums after sorting the opposite prices.
double p[K],g[K];
inline double h(double v) { return v==0 ? 0 : -v*log(v); }
void project(Edges &es, Price &x, const Price &y) {
    if(es.n==0) return;
    struct Pool {int end; double weight,cost;};
    Pool pool[N];
    double ratio[N];
    int list[N];
    for(int j=0;j<es.n;++j) {
        int z=es.id[j];
        ratio[j]=(y[z]-g[z])/p[z]; list[j]=j;
        assert(abs(ratio[j])<1e30);
    }
    sort(list,list+es.n,[&](int a,int b){return ratio[a]<ratio[b];});
    double m=double(es.mass)/S, last=2*h(m);
    int n=0;
    for(int j=0;j<es.n;++j) {
        int z=es.id[list[j]]; m+=p[z];
        double t=2*h(m);
        Pool e{j+1,p[z],t-last+y[z]-g[z]};
        last=t;
        while(n && e.cost*pool[n-1].weight < pool[n-1].cost*e.weight) {
            --n; e.cost+=pool[n].cost; e.weight+=pool[n].weight;
        }
        pool[n++]=e;
    }
    int j=0;
    for(int i=0;i<n;++i) {
        double r=pool[i].cost/pool[i].weight;
        while(j<pool[i].end) {
            int z=es.id[list[j++]];
            x[z]=p[z]*r+g[z]-y[z];
        }
    }
}

// Floating-point proposal. Only the integer tests above may accept a node.
struct Slope {
    double v,w;
    bool operator<(const Slope& s)const {return v<s.v;}
};
bool propose(const Node& a,const Price& x,const Price& y,double base) {
    Slope list[K];
    for(int j=0;j<a.nf;++j) {
        int z=a.free_id[j];
        double r=(x[z]+y[z]-g[z])/p[z];
        assert(abs(r)<1e30);
        list[j]={r,p[z]};
    }
    sort(list,list+a.nf);
    double b=double(Bfee)/S,c=double(Afee)/S;
    double m0=c/(3*b+4*c);
    double best=1e50,t0=double(a.mass)/S;
    double t1=t0,t2=t0;
    double sum=base;
    double sl=0.;
    if(t0>=m0)sl=-4*c;
    for(int j=0;j<a.nf;++j) {
        double r=list[j].v, w=list[j].w;
        double m=t0+w;
        if(t0<m0&&m>=m0)sl=clamp(1+log(m0)+r,-4*c,3*b);
        if(t1>=t0) t1=clamp(exp(clamp(3*b-1-r,-45.,0.)),t0,m);
        if(t2>=t0) t2=clamp(exp(clamp(-4*c-1-r,-45.,0.)),t0,m);
        t0=m;
    }
    if(t0<m0)sl=3*b;
    double s2=min(t1,max(m0,t2));
    if(t2>=m0)sl=-4*c;
    if(t1<=m0)sl=3*b;
    I ds=clamp<I>(I(sl*S),-4*Afee,3*Bfee);
    I den=4*Afee+3*Bfee;
    Tangent L{max<I>(1,I(t1*S)),3*Bfee,-Bfee};
    Tangent R{max<I>(1,I(s2*S)),ds,I((Wide(Afee)*(3*Bfee-ds)+den-1)/den)};
    for(Tangent t : {L,R}) {
        double v=double(t.t)/S, slope=log(v)+1-double(t.slope)/S;
        double q=sum+double(a.mass)/S*slope-v-double(t.intercept)/S;
        for(int j=0;j<a.nf;++j) {
            double z=list[j].v+slope;
            if(z>=0)break;
            q+=z*list[j].w;
        }
        best=min(best,q);
    }
    if(best<-1e-12)return false;
    return certified(a,x,y,L,R);
}


struct Family {
    int d,run,gap;
    int at(int i) const {return i%N*N+(i+d)%N;}
    Mask root() const {
        Mask a{};
        for(int z=0;z<K;++z) if(distanceOf(z)<d) a[z]=-1;
        for(int i=0;i<run;++i) a[at(i)]=1;
        if(run<N) a[at(run)]=a[at(N-1)]=-1;
        if(gap) {
            for(int i=1;i<=gap;++i) a[at(i)]=-1;
            if(gap<N-1) { assert(gap<N-2); a[at(gap+1)]=1; }
        }
        return a;
    }
    // Forbid run+1 adjacent ones and, if gap is set, gap+1 zeros.
    bool propagate(Mask& a) const {
        if(run==N) return true;
        bool changed;
        do {
            changed=false;
            for(int len : {run,-gap}) if(len) {
                int sign=len>0 ? 1:-1;
                for(int i=0;i<N;++i) {
                    int u=-1;
                    for(int j=0;j<=abs(len);++j) {
                        int z=at(i+j);
                        if(a[z]==-sign || (!a[z] && u>=0)) {u=-2; break;}
                        if(!a[z]) u=z;
                    }
                    if(u==-1) return false;
                    if(u>=0) {a[u]=-sign; changed=true;}
                }
            }
        } while(changed);
        return true;
    }
};
vector<Family> families() {
    vector<Family> fs;
    for(int d=11;d>=0;--d) {
        fs.push_back({d,N,0});
        for(int i=1;i<N;++i) if(i!=N-2) fs.push_back({d,1,i});
        for(int i=2;i<N;++i) fs.push_back({d,i,0});
    }
    return fs;
}
long long cap=0;
bool prove(const Family& fam, Mask mask, Price y, int depth=0) {
    ++stats.nodes; stats.depth=max(stats.depth,(long long)depth);
    if(cap && stats.nodes>cap) return false;
    if(!fam.propagate(mask)) {++stats.trivial;return true;}
    Node a(mask);
    Price x;
    int z=-1;
    for(int i=0;i<a.nf;++i) {
        int t=a.free_id[i]; if(z<0 || P[t]>P[z]) z=t;
    }
    double base=-double(a.paid)/S;
    for(const Edges& line:a.side)base+=2*h(double(line.mass)/S);
    int count = depth==0 ? 128 : 8;
    for(int k=1;k<=count;++k) {
        ++stats.sweeps;
        for(int j=0;j<N;++j) project(a.side[j],x,y);
        for(int j=N;j<2*N;++j) project(a.side[j],y,x);
        if((k&(k-1))==0 && propose(a,x,y,base))return true;
        if(z<0) break;
    }
    if(z<0 || depth>=K) {
        ++stats.fail; cerr<<"Unclosed node (depth "<<depth<<", free "<<a.nf<<")\n";
        for(int t=0;t<K;++t) if(mask[t]==1) cerr<<t<<' ';
        cerr<<'\n'; return false;
    }
    mask[z]=1;
    if(!prove(fam,mask,y,depth+1)) return false;
    mask[z]=-1;
    return prove(fam,mask,y,depth+1);
}
int main(int argc,char**argv) {
    read_data(); init_table();
    assert(sizeof(long long)==8);
    vector<Family> all=families();
    assert(all.size()==684);
    int first=argc>1 ? atoi(argv[1]):0, end=argc>2 ? atoi(argv[2]):int(all.size());
    cap=argc>3 ? atoll(argv[3]):0;
    assert(0<=first && first<end && end<=(int)all.size() && cap>=0);
    Price init;
    for(int z=0;z<K;++z) {
        p[z]=double(P[z])/S; g[z]=double(G[z])/S;
        init[z]=g[z]/2;
    }
    for(int i=first;i<end;++i) {
        auto f=all[i];
        stats={}; auto start=clock();
        bool ok=prove(f,f.root(),init);
        cout<<i<<" "<<f.d<<" "<<f.run<<" "<<f.gap<<" "<<(ok?"PASS":"FAIL")
            <<" "<<stats.nodes<<" "<<stats.certs<<" "<<stats.trivial
            <<" "<<stats.sweeps<<" "<<stats.tests<<" "<<stats.depth
            <<" "<<stats.minmargin<<" "<<double(clock()-start)/CLOCKS_PER_SEC<<endl;
        if(!ok) return 1;
        assert(stats.nodes==2*(stats.certs+stats.trivial)-1);
    }
    return 0;
}
