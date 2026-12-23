"""Reproduce the binary-constant certificate. Run with Python 3.10+, no -O."""
from intervals import Interval, Jet, Q, exact, dec

if not __debug__:
    raise RuntimeError("assertions required")

def log(x):
    if isinstance(x, int):
        x = exact(x)
    return x.log()

def H(x,y):
    return x*log(1+y/x) + y*log(1+x/y)

def symmetric(k,d):
    """Return I, S, R, tau for b=c, in units with the smaller contact diagonal 1."""
    A = k*k
    a = A+1-d
    y = k/(1+(k+2+1/k).sqrt())
    def L(t):
        return 2*H(t,y)
    def J(t):
        return 2*y*log(2)+H(t,2*y)-L(t)
    psi = L(d)+L(a)
    endpoint = L(A)+2*L(exact(1))-J(A)-H(exact(1),A+2*y)
    return H(d,a+2*y)+J(a)-L(d), J(a)+L(d), psi/2, psi-endpoint

def from_t(k,t):
    return symmetric(k,(1-t)*(k*k+1)/2)

def equations(k,t):
    i,s,r,_ = from_t(k,t)
    return (i-r,s-r)

def fixedpoint(k,t):
    f,g = equations(k,t)
    return (k-(424*f-129*g)/1000, t+(6*f+414*g)/1000)

def box(center,width):
    return Interval(center.l-width.u,center.u+width.u)

def isolate():
    k = dec('4.32290914808793834543291771676762378232185333')
    t = dec('0.05553249992614916765446494878557611256221149')
    w = exact(1)/10**40
    K = box(k,w)
    T = box(t,w)
    for f,df,dg in zip(fixedpoint(k,t),fixedpoint(Jet(K,1),T),fixedpoint(K,Jet(T,1))):
        assert df.d.abs_upper()+dg.d.abs_upper() < Q//4
    for f,x in zip(fixedpoint(k,t),(k,t)):
        assert (f-x).abs_upper() < w.l//4
    # A contraction of the box, with nonsingular preconditioner.
    assert 424*414+129*6 != 0
    i,s,r,tau = from_t(K,T)
    C = i/tau
    bound = dec('1.8183762015524457718490741800938021')
    assert (C-bound).abs_upper() < Q//10**34
    print("Unique root in box. C = 1.8183762015524457718490741800938021 +/- 1e-34")
    return K,T,C

def partitions(n):
    if n == 1:
        yield (0,)
    else:
        for part in partitions(n-1):
            for i in range(max(part)+2):
                yield part+(i,)

def entropy(p):
    total = sum(p)
    return sum(m*log(total/m) for m in p if m.l > 0)

def phi(p):
    a,b,c,d = p
    return 3*entropy(p)-2*entropy((a+b,c+d))-2*entropy((a+c,b+d))

def audit_hard(k,t):
    y = k/(1+(k+2+1/k).sqrt())
    a,d = (k*k+1)*(1+t)/2,(k*k+1)*(1-t)/2
    p = [a,y,y,d]
    for z,s in zip(p,('0.4698133939716945694669017258887226',
                      '0.0549039048967556313386620019463951',
                      '0.0549039048967556313386620019463951',
                      '0.4203787962347941678557742702184873')):
        assert (z/sum(p)-dec(s)).abs_upper() < Q//10**34
    ties = {(0,0,0,0),(0,0,0,1),(0,0,1,1),(0,1,0,1)}
    assert len(list(partitions(4))) == 15
    for g in partitions(4):
        if g not in ties:
            block_sum = sum(phi([p[j] if g[j] == i else exact(0) for j in range(4)])
                            for i in set(g))
            assert (phi(p)-block_sum).l > 0, g
    print("All 11 other partitions are strictly worse.")

def margins(k,d,C):
    i,s,r,tau = symmetric(k,d)
    return C*tau-i,C*tau-s,C*tau-r

def slope_bounds(k,d,C):
    """Lower bounds for d(M_S)/dv, d(M_R)/dv, uniform over v on the chord family."""
    A = k*k
    a = A+1-d
    h = A/(A+1+k)
    y = k/(1+(k+2+1/k).sqrt())
    def U(t):
        return log(t+y)+(y+h)/(t+y)
    def G(t):
        return (1+h/k)*log(t+k)-(h/k)*log(t)
    p = U(1)-U(0)
    w = -p-h/(2*k*A)
    return (C*w-p+(C-1)*(G(d)-G(1))-C*(U(A)-U(a)),
            C*w-(U(A)+U(1)-2*U(0))/2+(C-exact(1)/2)*(G(d)+G(a)-G(1)-G(A)))

def certify(name,f,lo,hi,derivative=False):
    """Adaptive closed bisection. Verify strict signs over the whole closed interval."""
    stack = [(lo.l,hi.u,0)]
    count = 0
    deepest = 0
    while stack:
        l,u,level = stack.pop()
        m = (l+u)//2
        interval = Interval(l,u)
        point = Interval(m,m)
        if u*10 > l*11:
            stack.extend([(m,u,level+1),(l,m,level+1)])
            continue
        values = f(Jet(interval,1))
        if derivative:
            signs = [z.d for z in values]
        elif all(z.v.l > 0 for z in values):
            signs = [z.v for z in values]
        else:
            signs = [x+z.d*(interval-point) for x,z in zip(f(point),values)]
        if all(x.l > 0 for x in signs):
            count += 1
            deepest = max(level,deepest)
        else:
            assert l < m < u and level < 42, (name,interval,signs)
            for a,b in [(m,u),(l,m)]:
                stack.append((a,b,level+1))
    print(f"{name:51} {count:5d} boxes   depth {deepest}",flush=True)

def main():
    K,T,C = isolate()
    audit_hard(K,T)
    l,mid,u = dec('4.315'),dec('4.321'),dec('4.5')
    one,tail = exact(1),exact(128)
    # Subdivide at the integer powers of two solely to control initial widths.
    def strips(name,f,pts):
        for a,b in zip(pts,pts[1:]):
            certify(name,f,a,b)
    def center(k):
        return (margins(k,(k*k+1)/2,C)[0],)
    strips("center I",center,[one,exact(2),exact(3),exact(4),l])

    # For k <= K, the cut moves linearly toward the center.
    def left(k):
        t = T+(k-K)*dec('3.6')
        d = (1-t)*(k*k+1)/2
        i,s,r = margins(k,d,C)
        return (i,r)
    certify("left I,R",left,l,mid)
    certify("left -I',-R'",lambda k:tuple(-z for z in left(k)),mid,K,True)
    assert (T+(l-K)*dec('3.6')).l > 0 and (T-dec('0.06')).u < 0
    # The lower bound for dM_R/dv increases with d. The following is
    # therefore sufficient both on the left and on the right.
    def near(k):
        return (slope_bounds(k,(1-T)*(k*k+1)/2,C)[1],)
    certify("R asymmetry",near,l,u)
    # For K <= k <= 4.5, T is now fixed.
    def right(k):
        return margins(k,(1-T)*(k*k+1)/2,C)[1:]
    certify("right S',R'",right,K,u,True)

    # For k >= K the same cut at d=5 works all the way to k=128.
    def five(k):
        return (*margins(k,exact(5),C)[:2],slope_bounds(k,exact(5),C)[0])
    def middle(k):
        d = (k*k+1)/2
        return (margins(k,d,C)[1],slope_bounds(k,d,C)[0])
    grid = [exact(x) for x in (5,6,7,8,10,12,16,20,24,32,40,48,64,80,96,128)]
    strips("d=5 I,S and S asymmetry",five,[K]+grid)
    strips("center S and S asymmetry",middle,[u]+grid)
    assert grid[-1].u == tail.l
    print("PASS")

if __name__ == '__main__':
    main()

