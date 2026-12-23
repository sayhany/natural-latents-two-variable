// Outward fixed-point check of a weighted pair inequality.
#include <algorithm>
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
struct Node{R s,j,r;};
struct Entry{R u,w;};
struct Verifier{
 R rho,theta,beta,eps2,coef,kstar,xy;
 R target,mult,coefS;
 vector<Entry> panels;
 long long nodes=0,arith=0;
 int depth=0;
 Verifier(Int t0,Int a0,Int m0,Int c0,int n){
    assert(1000000<=t0&&t0<=30000000);
    assert(a0>0&&a0<1000000&&m0>=0&&m0<=1000000&&c0>=0&&c0<=1000000);
    assert(2<=n&&n<=100);
    rho=ratio(t0,1000000+t0);
    target=ratio(a0,1000000);
    mult=ratio(m0,1000000);
    coefS=ratio(c0,1000000);
    theta=2*rho-1;beta=rmin(theta,ratio(1,4));
    eps2=sq(theta/(5+2*rho));
    coef=(2*rho-beta)*(1+beta)/2;
    kstar=sq(1+2*rho)/8;
    xy=sq(rho)*(1+beta)/(1+rho);
    for(int i=0;i<n;i++){
        int k=2*(n-i)-1;
        R u=ratio(2*i+1,2*n)-ratio(1,6*n*k);
        R w=ratio(k,2*n*n);
        panels.push_back({u,w});
    }
 }
 struct Params{R e,D,A,L,B,delta,dm,dp,ell;};
 // Ranges from (7) in Geometry.md. Intersections only remove impossible parameters.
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
    R f=(1-rho)/2;
    R a=rho+f*(coef+2*kstar)*s;
    R c=pos(j/2-(1-rho)/8),b2=f*sq(coef*s);
    p.ell=(c.lo()/(a.hi()+b2.hi()*c.lo()/a.lo())).lo();
    return true;
 }
 // (8) in Field.md with a nonnegative trial coefficient.
 R projection(const Node& b,const Params& p,R u,R c){
    if(p.ell.l<=0)return R(0);
    R b1=u*(2-3*c)+2*(1-u)*(b.s*p.dm-c);
    R b0=u*p.B+(1-u)*(b.s*p.L+c*p.dp)-2*c*p.A;
    R rc=rmax(absr(1-c),absr(1-(ratio(1,2)+rho)*c));
    R P=rmin(b1*(1+beta)/2,b1*rho*(1+beta))-(1-u)*b.s*xy*rc-pos(b0)*coef*b.s;
    R Q=-u*c*b.j/2-b0/2;
    R V=1+rho*u+(1-rho*u)*kstar*b.s;
    R W=-(1+rho*u)/8;
    R cov=P*p.ell+Q, var=V*p.ell+W;
    R z=choose(P,V,cov,var);
    return pos(z*(2*cov-z*var)).lo();
 }
 // One bracket in (10). A zero test is always available.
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
 bool test(const Node& b,const Params& p){
    R y=b.s*(2+b.r-p.e)/4;
    if(y.l>=scale)return true;
    R V=rmax(b.s*b.r/2,b.s*sq(b.r)/(b.r+4*p.e*sq(1-p.e/2)));
    R sep=2*V.lo()/(1+V.lo());
    R base=mult*logPrice(y)+coefS*sep;
    if(base.l>=target.h)return true;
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
    // Bisect the widest remaining range after scaling the j range by half.
    int ix=0;
    if(b.j.width()>b.s.width()*2)ix=1;
    if(b.r.width()>(ix==0?b.s.width():b.j.width()/2))ix=2;
    R& x=ix==0?b.s:(ix==1?b.j:b.r);
    Int mid=x.mid().l, hi=x.h;
    assert(mid>x.l&&mid<x.h);
    x.h=mid;
    if(!solve(b,d+1))return false;
    x.l=mid;x.h=hi;
    return solve(b,d+1);
 }
};
int main(int argc,char**argv){
    int n=argc>1?atoi(argv[1]):10;
    Int t,a,m,c;
    while(cin>>t>>a>>m>>c){
       Verifier v(t,a,m,c,n);
       clock_t start=clock();
       bool ok=v.solve({range(0,2),range(ratio(1,16),ratio(5,4)),range(1,2*v.rho)});
       cout<<t<<" "<<a<<" "<<m<<" "<<c<<" "<<(ok?"PASS":"FAIL")<<" "<<v.nodes<<" "<<v.arith<<" "<<v.depth<<" "<<double(clock()-start)/CLOCKS_PER_SEC<<endl;
       if(!ok)return 2;
    }
    return 0;
}
