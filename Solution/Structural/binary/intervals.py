"""Small outward interval arithmetic package. Only Python integers are trusted.
Integers in Interval.l and Interval.u represent multiples of 1/2**192.
A Jet carries an interval for a function and its first derivative.
"""
from math import isqrt
from functools import lru_cache

BITS = 192
Q = 1 << BITS

def ceil_div(a, b):
    return -((-a)//b)

def atanh2(n, d, steps):
    """Bound twice atanh(n/d) for 0 <= n/d <= 1/3.
    The caller ensures Q * 3 * (n/d)**(2*steps+1) <= 1.
    """
    assert 0 <= 3*n <= d and d > 0
    assert 3 * Q * n**(2*steps+1) <= d**(2*steps+1)
    t = n*Q//d
    t2 = (t*t) >> BITS
    y = t
    v = 0
    for i in range(1, 2*steps, 2):
        v += y//i
        y = (y*t2) >> BITS
    # t misses by < 1 ulp, t2 by < 2, y by < 3 inductively
    # (3/9 + 2/3 + 1 < 3), each summand by < 4 ulps.
    return 2*v, 2*v + 8*steps + 1

BASE = 128
TABLE = [atanh2(i-BASE, i+BASE, 63) for i in range(BASE, 2*BASE+1)]

@lru_cache(maxsize=100000)
def log_point(n):
    """Bound Q log(n/Q) directly, without libm or any floating-point calls."""
    assert n > 0
    e = n.bit_length()-1
    # n/2^e lies in [1,2). Use the preceding table entry.
    r = 1 << e
    i = n*BASE//r
    lo, hi = TABLE[i-BASE]
    a, b = atanh2(n*BASE-r*i, n*BASE+r*i, 12)
    l2, u2 = TABLE[-1]
    e -= BITS
    return lo+a+min(e*l2,e*u2), hi+b+max(e*l2,e*u2)

class Interval:
    __slots__ = ('l', 'u')
    def __init__(self, l, u):
        assert type(l) is int and type(u) is int and l <= u
        self.l, self.u = l, u
    def __repr__(self):
        # For diagnostics only.
        return f'[{self.l/Q:.10g}, {self.u/Q:.10g}]'
    def __add__(self, y):
        if isinstance(y, Jet):
            return NotImplemented
        y = exact(y)
        return Interval(self.l+y.l, self.u+y.u)
    __radd__ = __add__
    def __neg__(self):
        return Interval(-self.u, -self.l)
    def __sub__(self, y):
        return self + (-y)
    def __rsub__(self, y):
        return (-self) + y
    def __mul__(self, y):
        if isinstance(y, Jet):
            return NotImplemented
        y = exact(y)
        p = (self.l*y.l,self.l*y.u,self.u*y.l,self.u*y.u)
        return Interval(min(p) >> BITS, -(-max(p) >> BITS))
    __rmul__ = __mul__
    def reciprocal(self):
        assert self.l > 0 or self.u < 0
        return Interval(Q*Q//self.u,ceil_div(Q*Q,self.l))
    def __truediv__(self, y):
        if isinstance(y, Jet):
            return NotImplemented
        return self*exact(y).reciprocal()
    def __rtruediv__(self, y):
        return self.reciprocal()*y
    def sqrt(self):
        assert self.l >= 0
        return Interval(isqrt(self.l*Q), isqrt(self.u*Q)+1)
    def log(self):
        assert self.l > 0
        return Interval(log_point(self.l)[0],log_point(self.u)[1])
    def abs_upper(self):
        return max(abs(self.l),abs(self.u))
    def subset(self, y):
        return y.l <= self.l and self.u <= y.u

def exact(x):
    if isinstance(x, Interval):
        return x
    assert type(x) is int
    return Interval(Q*x,Q*x)

def dec(s):
    """Enclose a decimal supplied as a string."""
    if s.startswith('-'):
        return -dec(s[1:])
    a, _, b = s.partition('.')
    n, d = int(a+b) * Q, 10**len(b)
    return Interval(n//d, ceil_div(n,d))

class Jet:
    __slots__ = ('v','d')
    def __init__(self,v,d):
        self.v, self.d = exact(v),exact(d)
    def __add__(self, y):
        if isinstance(y, Jet):
            return Jet(self.v+y.v,self.d+y.d)
        return Jet(self.v+y,self.d)
    __radd__ = __add__
    def __neg__(self):
        return Jet(-self.v,-self.d)
    def __sub__(self, y):
        return self+(-y)
    def __rsub__(self, y):
        return (-self)+y
    def __mul__(self,y):
        if isinstance(y, Jet):
            return Jet(self.v*y.v,self.d*y.v+self.v*y.d)
        return Jet(self.v*y,self.d*y)
    __rmul__ = __mul__
    def reciprocal(self):
        r = self.v.reciprocal()
        return Jet(r,-self.d*r*r)
    def __truediv__(self,y):
        if isinstance(y, Jet):
            return self*y.reciprocal()
        return Jet(self.v/y,self.d/y)
    def __rtruediv__(self,y):
        return self.reciprocal()*y
    def sqrt(self):
        r = self.v.sqrt()
        return Jet(r,self.d/(2*r))
    def log(self):
        return Jet(self.v.log(),self.d/self.v)

