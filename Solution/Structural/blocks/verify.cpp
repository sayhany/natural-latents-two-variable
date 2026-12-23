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
constexpr I Delta = 240, Transfer = 39000;
I P[K], G[K];
int distanceOf(int z) {
    int d = abs(z/N - z%N);
    return min(d, N-d);
}
struct Window { I left, right, fee; };
vector<Window> windows;

void read_data() {
    int n,nw,scale;
    cin>>n>>nw>>scale;
    assert(cin && n==N && scale==960 && nw==481);
    I p[N],g[N/2+1];
    for(auto &v:p) cin>>v;
    for(auto &v:g) cin>>v;
    assert(cin);
    for(int i=1;i<N;++i) assert(p[i]==p[N-i]);
    I total=0;
    for(int z=0;z<K;++z) {
        int d=distanceOf(z);
        P[z]=p[d]; G[z]=g[d];
        assert(0<=P[z] && P[z]<=S/N && abs(G[z])<=S/8);
        assert(P[z] || G[z]<0);
        total+=P[z];
    }
    assert(total==S-46);
    int prev=0;
    for(int j=0;j<nw;++j) {
        I a,b,c;
        cin>>a>>b>>c;
        assert(cin && a==prev && a<b && b<=scale && -S<=c && c<=0);
        windows.push_back({max<I>(0,a*S/scale-Delta),
                      min<I>(S,(b*S+scale-1)/scale+Delta),c});
        prev=b;
    }
    assert(prev==scale);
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

// On [a,b] the fractional knapsack cost is v + (M-a) * c / p.
// The floating point operations only suggest an integer tangent point.
// A tangent at ANY q in [1,S] yields a lower bound.
I segment_bound(I a,I b,I v,I c,I p,int &j) {
    assert(0<=a && a<=b && b<=S && p>0 && b-a<=p);
    int w=windows.size();
    while(j<w && windows[j].right<a) ++j;
    assert(j<w && windows[j].left<=b);
    I best=numeric_limits<I>::max();
    double r=-1.-double(c)/p;
    double u=double(S)*exp(clamp(r,-40.,0.));
    assert(0<=u && u<=2.*S);
    for(int t=j;t<w && windows[t].left<=b;++t) {
        I l=max(a,windows[t].left), h=min(b,windows[t].right);
        assert(l<=h);
        I q=max<I>(1,clamp<I>(I(u),l,h));
        I d=log_grid(q)+S;
        I m=(Wide(c)*S+Wide(d)*p>=0 ? l:h);
        I value=v+I(Wide(m-a)*c/p)+I(Wide(m)*d/S)-q-windows[t].fee;
        best=min(best,value);
    }
    return best;
}
struct Stats {
    long long nodes=0,certs=0,trivial=0,sweeps=0,tests=0,fail=0,depth=0;
    I minmargin=numeric_limits<I>::max();
} stats;
bool verify(const Node& a,const Price& x,const Price& y) {
    ++stats.tests;
    I row[K],col[K],diff[K];
    int perm[K];
    for(int j=0;j<a.nf;++j) {
        int z=a.free_id[j]; perm[j]=z;
        if(!(abs(x[z])<=0.2 && abs(y[z])<=0.2)) return false;
        row[z]=I(x[z]*S); col[z]=I(y[z]*S);
        diff[z]=row[z]+col[z]-G[z];
    }
    I v=-a.paid;
    for(int j=0;j<2*N;++j)
        v+=local_min(a.side[j],j<N ? row:col);
    sort(perm,perm+a.nf,[&](int i,int j){
        return Wide(diff[i])*P[j]<Wide(diff[j])*P[i];
    });
    // Strictly more than 2N * 2 * 101 + 100 + 2 units for
    // all log errors and divisions in any one bound, plus transfer.
    constexpr I tol=Transfer+15000;
    I m=a.mass, best=numeric_limits<I>::max();
    int w=0;
    for(int j=0;j<a.nf;++j) {
        int z=perm[j];
        best=min(best,segment_bound(m,m+P[z],v,diff[z],P[z],w));
        if(best<=tol) return false;
        m+=P[z]; v+=diff[z];
    }
    if(!a.nf) best=segment_bound(m,m,v,0,1,w);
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
    for(int d=N/2;d>=0;--d) {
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
    int count = depth==0 ? 128 : 8;
    for(int k=1;k<=count;++k) {
        ++stats.sweeps;
        for(int j=0;j<N;++j) project(a.side[j],x,y);
        for(int j=N;j<2*N;++j) project(a.side[j],y,x);
        if((k&(k-1))==0 && verify(a,x,y)) return true;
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
    assert(all.size()==912);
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
