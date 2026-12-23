"""Check the continuous strict local optimum via real ball arithmetic."""
from calculus import *
from pathlib import Path
center=[R(a).mid() for a in Path(__file__).with_name('seed.txt').read_text().split()]
def certify(n=24):
    eps=R(1)/2**86
    x=[y+R(0,eps) for y in center]
    b,A0,_=kkt(center,n)
    _,A,y=kkt(x,n)
    c=1/(2*(y-1))
    print("c",c.str(25))
    assert R("1.8187821830137466874415")<c<R("1.8187821830137466874417")
    I=Matrix([[int(i==j) for i in range(N+M)] for j in range(N+M)])
    R0=A0.mid().inv().mid()
    d=R0*b
    J=I-R0*A
    err=max(abs(y).upper() for y in d)
    rate=max(sum(abs(z).upper() for z in row) for row in J.tolist())
    print("contraction",rate.str(6),"residual",err.str(6),flush=True)
    assert err+eps*rate<eps
    H=Matrix([l[:N] for l in A.tolist()[:N]])
    D=A.tolist()[N:]
    # use parameters m and the three dictionary variables
    free=[0,7,8,9]
    active=list(range(1,7))
    D1=Matrix([[l[i] for i in active] for l in D])
    D2=Matrix([[l[i] for i in free] for l in D])
    Y=-D1.inv()*D2
    Z=Matrix([Y.tolist()[active.index(i)] if i in active
              else [int(i==j) for j in free] for i in range(N)])
    B=Z.transpose()*H*Z
    print("minors of reduced Hessian")
    for i in range(1,5):
        minor=Matrix([l[:i] for l in B.tolist()[:i]]).det()
        print(i,minor.str(8))
        assert minor>0
    return x,c

def check(x,c):
    m,l,r,wl,wr,a,b,pi,f,g=x[:N]
    assert 0<l<a<b<r<1 and wl>0 and wr>0 and 0<m<1
    assert R(".274")<a<b<R(".279") and 1-wl-wr < R(".005")
    assert h(m)/(2*c)>R(".19")
    assert 0<pi<1 and 0<f<1-g<1
    co=coeffs(pi,f,g)
    # X threshold at the high atom. The curve between cuts has
    # p in [p1,p0] and q in [q1,q0].
    def gradient(p,q):
        return dh(p+q)-2*dh(p/m),dh(p+q)-2*dh(q/(1-m))
    p1=r*wr
    p0=m-wl*l
    q1=(1-r)*wr
    q0=1-m-wl*(1-l)
    assert 0<p1<p0<m and 0<q1<q0<1-m
    u,v=gradient(p1,q1)
    assert u>0 and v<0
    print("X slope",u.str(10),v.str(10))
    U,V=gradient(p1.union(p0),q1.union(q0))
    arc=a.union(b)
    assert U+(1-arc)/arc*V<0
    # g=-h-c*J+2*y*h. The scalar's value and first derivative.
    def val(t,y=0):
        z=root(t,co)
        A=2*y-1-2*c
        return A*h(t)-3*c*t*z.log()+c*poly(co,z).log(),A*dh(t)-3*c*z.log()
    def meet(y):
        s,d=val(l,y)
        return val(a,y)[0]-s-(a-l)*d
    Ly=meet(0)/(meet(0)-meet(1))
    gl,nu=val(l,Ly)
    ell0=gl-nu*l
    def w(t):
        j,d=val(t,Ly)
        return (j-ell0)/t-nu,(j-t*d-ell0)/(-2*(1-t).log())
    _,da=w(a)
    Fb,db=w(b)
    Fr,dr=w(r)
    Lx=(Fr-Fb-(ell(r)-ell(b))*dr)/(u+(1-r)*v/r+(ell(r)-ell(b))*v/(r*r*dell(r)))
    Ls=-dr-Lx*v/(r*r*dell(r))
    print("weights Y,X,suffix",*(v.str(9) for v in [Ly,Lx,Ls]))
    print("suffix atom weights",(-da).str(9),(Ls+db).str(9))
    assert Lx>0 and Ly>0 and Ly+Lx+Ls<1 and 0 < -da < -db < Ls
    assert b*u+(1-b)*v<0 and u<ell(b)
    assert r*u+(1-r)*v>0 and -v<ell(1-r)
    # Check the curvature pattern by Descartes' rule.
    def curvature(y):
        a=[(1+2*c-2*y)*sum((j-i)**2*co[i]*co[j] for i in range(4)
             for j in range(i+1,4) if i+j==k) -
              c*sum(i*(3-j)*co[i]*co[j] for i in range(4)
             for j in range(4) if i+j==k) for k in range(1,6)]
        print("signs", ''.join('+' if t>0 else '-' if t<0 else '0' for t in a))
        signs=[]
        for h0 in a:
            assert h0>0 or h0<0
            signs.append(h0>0)
        assert not signs[0] and not signs[-1] and sum(t!=s for t,s in zip(signs,signs[1:]))==2
        def sign(t):
            z=root(t,co)
            return sum(aa*z**k for k,aa in enumerate(a))
        return sign
    t0=R(".304")
    t1=R(".73")
    assert b<t0<t1<r
    s=curvature(Ly)
    assert s(l)<0 and s(a)>0
    s=curvature(Ly+Ls)
    assert s(a)>0 and s(t1)>0 and s(r)<0
    s=curvature(Ly+Ls+Lx)
    assert s(t0)>0 and s(t1)>0
    for t,targets in [(t0,[R(0),t0*u-2*h(t0)]),
                      (t1,[t1*u-2*h(t1),t1*u+(1-t1)*v])]:
        gap=t*(Fb+(ell(b)-ell(t))*Ls-w(t)[0])
        for delta in targets:
            assert gap+Lx*delta>0
            print("endpoint slack",(gap+Lx*delta).str(9))
    print("all inequalities passed")

if __name__=='__main__':
    check(*certify())

