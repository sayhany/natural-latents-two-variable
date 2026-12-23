// Reuse the outward fixed-point machinery of ../weighted/pairs.cpp.
#include <algorithm>
#include <cmath>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <iostream>
#include <iomanip>
#include <vector>
#ifdef NDEBUG
#error Verification requires assertions
#endif
using namespace std;
using Int=int64_t;
using Big=__int128_t;
constexpr int bits=40;
constexpr Int scale=Int(1)<<bits;
Int down(Big p,Int q) {
    assert(q>0);
    Big z=p/q-(p%q<0);
    assert(z>=-(Big(1)<<61)&&z<=Big(1)<<61);
    return Int(z);
}
Int shiftDown(Big p) {
    Big z=p>>bits;
    assert(z>=-(Big(1)<<61)&&z<=Big(1)<<61);
    return Int(z);
}
struct R {
    Int l,h;
    R(int n=0):l(Int(n)*scale),h(l){}
    R(Int a,Int b):l(a),h(b){}
    Int width()const{return h-l;}
    R lo()const{return {l,l};}
    R hi()const{return {h,h};}
    R mid()const{Int m=l+(h-l)/2;return {m,m};}
    bool clip(R x){l=max(l,x.l);h=min(h,x.h);return h>=l;}
};
R ratio(Int n,Int d) {return {down(Big(n)*scale,d),-down(-Big(n)*scale,d)};}
R operator+(R x,R y){return {x.l+y.l,x.h+y.h};}
R operator-(R x,R y){return {x.l-y.h,x.h-y.l};}
R operator-(R x){return {-x.h,-x.l};}
R operator*(R x,R y){
    Big a=Big(x.l)*y.l,b=Big(x.l)*y.h,c=Big(x.h)*y.l,d=Big(x.h)*y.h;
    return {shiftDown(min(min(a,b),min(c,d))),-shiftDown(-max(max(a,b),max(c,d)))};
}
R operator/(R x,R y){
    assert(y.l>0);
    return {down(Big(x.l)*scale,x.l>=0?y.h:y.l),-down(-Big(x.h)*scale,x.h>=0?y.l:y.h)};
}
R operator/(R x,int n){return {down(x.l,n),-down(-Big(x.h),n)};}
R sq(R x) {
    Big a=Big(x.l)*x.l,b=Big(x.h)*x.h;
    return {x.l<=0&&x.h>=0?0:shiftDown(min(a,b)),-shiftDown(-max(a,b))};
}
R rmax(R x,R y){return {max(x.l,y.l),max(x.h,y.h)};}
R rmin(R x,R y){return {min(x.l,y.l),min(x.h,y.h)};}
R range(R x,R y){return {x.l,y.h};}
R pos(R x){return rmax(x,0);}
R absr(R x){return rmax(x,-x);}
ostream &operator<<(ostream&o,R x){return o<<"["<<double(x.l)/scale<<","<<double(x.h)/scale<<"]";}
R logPrice(R y){
    // returns a lower bound on -log(1-y), assuming 0<=y<1.
    R x=pos(y.lo());
    R t=x/(2-x),u=sq(t),f;
    for(int k=29;k>0;k-=2)f=f*u+ratio(1,k);
    return 2*t*f;
}
// Select a nonnegative dyadic z <= cap such that z*V <= 2*P.
R choose(R P,R V,R cov,R var){
    if(P.l<=0||cov.l<=0)return R(0);
    Int bound=16*scale;
    if(V.h>0)bound=Int(min(Big(bound),Big(P.l)*scale*2/V.h));
    if(var.h>0)bound=Int(min(Big(bound),Big(cov.l)*scale/var.h));
    return R(bound,bound);
}

Int sqrt_floor(Int s){
    assert(s>=0);
    Big y=Big(s)*scale;
    // A floating estimate, corrected and checked by integer comparisons.
    Int x=Int(sqrt((long double)y));
    while(Big(x)*x>y)--x;
    while(Big(x+1)*(x+1)<=y)++x;
    assert(x>=0&&Big(x)*x<=y&&y<Big(x+1)*(x+1));
    return x;
}
R root(R s){return {sqrt_floor(s.l),sqrt_floor(s.h)+1};}
R priceLogRatio(R z, R v){
    // z >= |v|.  Lower endpoint may correspond to a negative sum.
    R den=(1+z.lo())*(1+v.lo());
    if(den.l<=0||z.l+v.l<=0)return 0;
    R num=(1-z.lo())*(1-v.lo());
    R r=(num/den).hi();
    if(r.l>=scale)return 0;
    R val;
    for(int i=0;i<20&&r.h<=scale/2;i++){
        val=val+ratio(69314718,100000000);
        r=r*2;
    }
    // valid even at shifted r=0
    return 2*(val+logPrice(1-r));
}
R negexpLow(R x){
    R t=pos(1-x/16384);
    for(int k=0;k<14;k++)t=sq(t).lo();
    return t;
}
R complement(R x){
    R t=(1/(1+x/16384)).hi();
    for(int k=0;k<14;k++)t=sq(t).hi();
    return pos(1-t);
}
R phi(R x){return pos(x-1+negexpLow(x)).lo();}
struct Tilt{
    R rho,theta,eta,fee,rate,tau;
    R a0,a1,a2,a3,mu;
    array<R,6> lift;
    long long nodes=0;
    int depth=0;
    Tilt(R r,R alpha,R mult,R aa,R g):rho(r),theta(2*r-1){
        eta=(3*aa*(1-r)-(1+r))/(6*aa);
        fee=2*g/aa;
        rate=alpha/(fee*mult);
        assert(eta.l>0);
        auto read=[](){
            Int x;assert(cin>>x);assert(x>=-50000000&&x<=50000000);
            return ratio(x,1000000);
        };
        mu=read();assert(mu.l>=0);
        tau=root(mu/(2*alpha));
        a0=read();a1=read();a2=read();a3=read();
        for(R &c:lift){c=read();assert(c.l>=0);}
    }
    // Pointwise lower bound on the saving for the given information floor.
    R amount(R z,R v){
        R x=pos((eta*priceLogRatio(z,v)).lo());
        R f=phi(pos(x-fee).lo());
        if(mu.l>0){
            R sqLoss=sq(pos(root(pos(1-negexpLow(x)))-tau));
            f=rmax(f,phi(x)-fee*sqLoss);
        }
        return complement((rate*f).lo());
    }
    R multiplier(R z){
        R y;
        for(int k=5;k>=0;k--)y=y*sq(z)+lift[k];
        return z*y;
    }
    R val(R z,R v){
        R a=sq(z),b=sq(v),p=z*v;
        R left=multiplier(z)*(v-rho*z*(1+b)/(1+theta*a));
        R right=multiplier(v)*(z-rho*v*(1+a)/(1+theta*b));
        return a0+(a0+4*a1)*(a+b)+(4*a0+16*a2)*p+
                 (a0+8*a1+16*a3)*(a*b)+left+right;
    }
    R deriv(R z,R v){
        R d,a=sq(z),b=sq(v);
        for(int k=5;k>=0;k--)d=d*a+(2*k+1)*lift[k];
        R g=1+theta*a;
        R left=d*(v-rho*z*(1+b)/g)-multiplier(z)*rho*(1+b)*(1-theta*a)/sq(g);
        R right=multiplier(v)*(1-rho*v*2*z/(1+theta*b));
        return 2*(a0+4*a1)*z+(4*a0+16*a2)*v+
            2*(a0+8*a1+16*a3)*(z*b)+left+right;
    }
    bool proof(R z,R v,int d=0){
        ++nodes;depth=max(depth,d);
        if(z.h<v.l||z.h< -v.h)return true;
        R M=pos((1-sq(z))*(1-sq(v)));
        R b=val(z,v);
        if(b.h<=0)return true;
        R test=M.lo()*amount(z,v);
        if(test.l>=b.h)return true;
        if(d>7){
            R c=z.mid(),w=v.mid();
            R ub=val(c,w)+deriv(z,v)*(z-c)+deriv(v,z)*(v-w);
            if(test.l>=ub.h)return true;
        }
        if(d>=62||nodes>=500000){
            cerr<<setprecision(13)<<"tilt unresolved "<<z<<" "<<v<<" "
                <<test<<" < "<<b<<" at "<<nodes<<endl;return false;
        }
        R& x=z.width()>v.width()?z:v;
        Int mid=x.mid().l,hi=x.h;assert(x.l<mid&&mid<hi);
        x.h=mid;if(!proof(z,v,d+1))return false;
        x.l=mid;x.h=hi;return proof(z,v,d+1);
    }
    R price(R s,R j,R r){
        return a0+s*(a1+a2*r+a3*s*j);
    }
};


struct Node{R s,j,r;};
struct Entry{R u,w;};
struct Verifier{
 R rho,theta,eps2,xy,hm,shrinkA;
 R target,mult,coefS;
 vector<Entry> panels;
 vector<Tilt> planes;
 long long nodes=0,arith=0,tiltNodes=0;
 int depth=0;
 Verifier(Int t0,Int a0,Int m0,Int c0,Int p0,Int g0,Int np,int n){
    assert(1000000<=t0&&t0<=30000000);
    assert(a0>0&&a0<1000000&&m0>0&&m0<=1000000&&c0>=0&&c0<=1000000);
    assert(p0>=3000000&&p0<=24000000&&g0>0&&g0<=1000000000);
    assert(2<=n&&n<=100&&0<=np&&np<=40);
    assert(logPrice(ratio(1,2)).l>ratio(69314718,100000000).h);
    rho=ratio(t0,1000000+t0);
    target=ratio(a0,1000000);
    mult=ratio(m0,1000000);
    coefS=ratio(c0,1000000);
    theta=2*rho-1;
    eps2=sq(theta/(5+2*rho));
    xy=sq(rho)/(1+rho);
    R l0=(1-rho)/2,h0=4*rho*(1-sq(rho))/(3*(1+2*rho));
    hm=sq((h0-l0)/(h0+l0))*sq(1+2*rho)/8;
    shrinkA=1+pos(theta-ratio(2,5));
    for(int i=0;i<n;i++){
        int k=2*(n-i)-1;
        R u=ratio(2*i+1,2*n)-ratio(1,6*n*k);
        R w=ratio(k,2*n*n);
        panels.push_back({u,w});
    }
    for(int i=0;i<np;i++)
       planes.emplace_back(rho,target,mult,ratio(p0,1000000),ratio(g0,1000000000));
 }
 bool checkPlanes(){
    for(Tilt &p:planes){
        if(!p.proof(range(0,1),range(-1,1)))return false;
        tiltNodes+=p.nodes;
    }
    return true;
 }
 struct Params{R e,D,A,L,B,delta,dm,dp,q,g0,g1;};
 // Same geometry as in ../weighted, with the mixed Hessian constraints.
 bool shrink(Node& b,Params& p){
    R &s=b.s,&j=b.j,&r=b.r;
    for(int k=0;k<4;k++){
       R e=s*j;
       if(!e.clip(range(0,1)))return false;
       R d=eps2*(1-sq(1-e));
       R y=sq(1+r)+d;
       if(!r.clip(range(2*rho-theta*e,2*rho-e+(1-rho)*s*y/4)))return false;
       R mm=16-4*s*r;
       if(mm.h<=0)return false;
       R jl=sq(r.lo())/(mm.hi()*sq(1-e.lo()/2));
       if(!j.clip(range(jl,y/8)))return false;
       if(!s.clip(range(0,rmin(4/(1+r),1/j))))return false;
    }
    p.e=rmin(s*j,1);
    p.D=eps2*(1-sq(1-p.e));
    p.A=(1+r)/4;
    p.L=sq(p.A)+p.D/16;
    p.B=(r+p.e)/4;
    p.delta=p.B-s*p.L;
    p.dm=r*(2*rho+1)/(8*rho);p.dp=2*p.A-p.dm;
    return true;
 }
 bool mixed(const Node& b,Params& p){
    R s=b.s,j=b.j;
    R ca0=(j/2-(1-rho)*(p.A/2+p.D/8)).lo();
    R ca1=(theta+(1-rho)*s*(p.A+hm/2)).hi();
    R wa=(-j/2+2*(1-rho)*p.L).hi();
    R z=(theta*j/2).hi();
    if(s.l>0)z=rmin(z,((2*rho-b.r.lo())/(2*s.lo())).hi());
    R Rmax=(wa+z).hi();
    R f=(1-rho).hi()/2,m=(4*hm*s).hi(),S=s.hi();
    auto impossible=[&](R y){
        R A=rmin(Rmax,wa+theta*y);
        R B=shrinkA*y-j.lo()/2+f*(sq(ratio(1,2)+S*y)+m*y);
        R C=ca0-ca1*y;
        return A.h<0||B.h<0||sq(pos(C)).l>(A.hi()*B.hi()).h;
    };
    if(impossible(j.hi()))return false;
    R lo,hi=j.hi();
    for(int k=0;k<18;k++){
       R x=range(lo,hi).mid();
       if(impossible(x))lo=x;else hi=x;
    }
    p.q=lo;
    R g=choose(1,1,ca0-ca1*lo,Rmax);
    p.g0=(2*g*ca0-sq(g)*Rmax).lo();
    p.g1=(2*g*ca1).hi();
    return true;
 }
 // Entropy projection with q=K/s^2.
 R projection(const Node& b,const Params& p,R u,R c){
    R b1=u*(2-3*c)+2*(1-u)*(b.s*p.dm-c);
    R b0=u*p.B+(1-u)*(b.s*p.L+c*p.dp)-2*c*p.A;
    R rc=rmax(absr(1-c),absr(1-(ratio(1,2)+rho)*c));
    R P=b1-b0*b.s-2*(1-u)*b.s*xy*rc;
    R Q=-u*c*b.j/2-b0/2;
    R V=(1+rho*u)*(2-b.s/2)+2*(1-rho*u)*hm*b.s+u*p.g1;
    R W=-(1+rho*u)/8-u*p.g0;
    R cov=P*p.q+Q, var=V*p.q+W;
    R z=choose(P,V,cov,var);
    return pos(z*(2*cov-z*var)).lo();
 }
 // Positive test at the panel mean, as in the previous verifier.
 R panel(const Node& b,const Params& p,R u,R C){
    R s=b.s,c=s*C,D=p.D,A=p.A,B=p.B,L=p.L;
    R G=projection(b,p,u,c);
    R nQ=sq(ratio(1,2)-2*c*A+s*sq(C))+sq(1-c)*D/4;
    R nP=b.j*sq(1-c)+s*sq(C)*((1+b.r)*(1-c)+s*sq(C));
    R mu=u*B+(1-u)*s*L-2*c*A+s*sq(C);
    R var=(1-u)*nQ+u*nP-sq(mu)-G;
    R k=choose(ratio(1,2),(1-u)*mu,p.delta,var);
    return pos(k*(2*p.delta-k*var)).lo();
 }
 R floorMI(const Node& b,const Params& p){
    // A bound for either orientation separately, using the raw product.
    R d=root(p.D).hi();
    R m=p.B-d/2, q=b.s*sq(1+b.r+d)/16;
    R delta=m-q;
    R mean=(m+2*q)/3;
    R var=(sq(1+d)/2+b.j)/3-sq(mean);
    R k=choose(ratio(1,2),2*mean/3,delta,var);
    return pos(k*(delta-k*var/2)).lo();
 }
 R spectral(const Node& b,const Params& p,R h){
    if(h.l<=0)return 0;
    R f=root(hm*p.e)+p.e/4;
    R delta=b.r/4-p.e-b.s*sq(f)/h;
    if(delta.l<=0)return 0;
    R loss=sq(delta.lo())/(2*(sq((1-p.e)/2)+h*b.j));
    // 0.9 is an optional downward truncation inside the logarithm.
    return logPrice(rmin(ratio(9,10),loss));
 }
 bool test(const Node& b,Params& p){
    R y=b.s*(2+b.r-p.e)/4;
    if(y.l>=scale)return true;
    R V=rmax(b.s*b.r/2,b.s*sq(b.r)/(b.r+4*p.e*sq(1-p.e/2)));
    R sep=2*V.lo()/(1+V.lo());
    R price=logPrice(y);
    if((mult*price+coefS*sep).l>=target.h)return true;
    R refund;
    if(!planes.empty()){
        R floor=floorMI(b,p);
        for(Tilt &t:planes)if(floor.l>=t.mu.h)
            refund=rmax(refund,t.price(b.s,b.j,b.r).lo());
    }
    if((y+refund).l>=scale)return true;
    price=rmax(price+spectral(b,p,1-y),logPrice(y+refund));
    R base=mult*price+coefS*sep;
    if(base.l>=target.h)return true;
    if(!mixed(b,p))return true;
    if(p.delta.l<=0)return false;
    R score;
    R M=(b.j*8/(sq(1+b.r)+p.D)).mid();
    for(auto [u,w]:panels){
        R val;
        for(auto l:{2-M*ratio(94,100),ratio(106,100),ratio(143,100),ratio(23,10)}){
            R C=(p.A*pos(1-u*l)).mid();
            val=rmax(val,panel(b,p,u,C));
        }
        score=score+w*val;
    }
    return (base+score).l>=target.h;
 }
 bool solve(Node b,int d=0){
    nodes++; depth=max(depth,d);
    Params p;
    if(!shrink(b,p))return true;
    if(test(b,p)){arith++;return true;}
    if(d>76||nodes>30000000){
        cerr<<setprecision(13)<<"unresolved "<<b.s<<" "<<b.j<<" "<<b.r<<" after "<<nodes<<endl;
        return false;
    }
    int ix=0;
    if(b.j.width()>b.s.width()*2)ix=1;
    if(b.r.width()>(ix==0?b.s.width():b.j.width()/2))ix=2;
    R& y=ix==0?b.s:(ix==1?b.j:b.r);
    Int mid=y.mid().l, hi=y.h;
    assert(mid>y.l&&mid<y.h);
    y.h=mid;
    if(!solve(b,d+1))return false;
    y.l=mid;y.h=hi;
    return solve(b,d+1);
 }
};
int main(int argc,char**argv){
    int n=argc>1?atoi(argv[1]):10;
    Int t,a,m,c,p,g,num;
    while(cin>>t>>a>>m>>c>>p>>g>>num){
       Verifier v(t,a,m,c,p,g,num,n);
       clock_t start=clock();
       bool ok=v.checkPlanes()&&v.solve({range(0,2),range(ratio(1,16),ratio(5,4)),range(1,2*v.rho)});
       cout<<t<<" "<<a<<" "<<m<<" "<<c<<" "<<p<<" "<<g<<" "<<num<<" "<<(ok?"PASS":"FAIL")<<" "<<v.tiltNodes<<" "<<v.nodes<<" "<<v.arith<<" "<<v.depth<<" "<<double(clock()-start)/CLOCKS_PER_SEC<<endl;
    }
    return 0;
}
