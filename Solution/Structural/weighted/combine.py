"""Verify the race comparison and combine the weighted stochastic bounds.

Run with a path to the compiled verifier to perform the complete check.
Without it this checks the algebra, conditional on all lines of the schedule.
Only Python 3 standard library modules are used.
"""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise RuntimeError("assertions are required")

def plus(*terms):
    result={}
    for poly in terms:
        for key,c in poly.items():
            result[key]=result.get(key,0)+c
    return {k:c for k,c in result.items() if c}

def times(*terms):
    v={(0,0):1}
    for term in terms:
        if isinstance(term,int):
            v={key:c*term for key,c in v.items()}
        else:
            new={}
            for (i,j),c in v.items():
                for (k,l),d in term.items():
                    key=(i+k,j+l)
                    new[key]=new.get(key,0)+c*d
            v=new
    return v

def power(p,n):
    return times(*([p]*n))

def check_bernstein(p):
    m=max(i for i,j in p)
    n=max(j for i,j in p)
    # All coefficients after substituting s/(1+s),t/(1+t)
    # and multiplying by (1+s)^m(1+t)^n are nonnegative.
    for k in range(m+1):
        for l in range(n+1):
            c=sum(v*comb(m-i,k-i)*comb(n-j,l-j)
                  for (i,j),v in p.items() if i<=k and j<=l)
            assert c>=0

def check_cubic():
    M={(0,0):1,(0,2):3,(1,1):-3,(1,3):-1}
    X={(0,0):1,(2,0):-1}
    Z={(0,0):1,(0,2):-1}
    A={(0,0):1,(1,1):-1}
    B=plus(times(67,X),times(33,Z,A))
    P=plus(times(M,power(B,3)),times(-100**3,power(X,6)))
    check_bernstein({(i,i+j):v for (i,j),v in P.items()})
    check_bernstein({(i+j,j):v for (i,j),v in P.items()})

def ceil_div(x,y):
    return -((-x)//y)

def upper_zeta(j):
    # Integral bound for the positive tail.
    k=2000
    Q=10**32
    return (F(sum(ceil_div(Q,i**j) for i in range(1,k+1)),Q)
            +F(1,(j-1)*k**(j-1)))

N=22
zetas={j:upper_zeta(j) for j in range(2,N+1)}

def race_price(a):
    v=sum(z/(j*a**(j-1)) for j,z in zetas.items())
    v+=F(2,(N+1)*a**N)/(1-1/a)
    Q=10**9
    return F(ceil_div(Q*v.numerator,v.denominator),Q)

def compute(lines):
    assert lines and all(len(r)==5 for r in lines)
    assert lines[0][0]==10**6
    y=F(0)
    previous=None
    for row in reversed(lines):
        t,alpha,beta,co,a=(F(k,10**6) for k in row)
        assert alpha>0 and a>=3 and t>=1 and co>=0 and beta>=0
        saving=F(39,275) if a>=4 else F(3,25)
        multiplier=3*race_price(a)/alpha
        assert multiplier*co<=saving
        A=1+multiplier*(1+beta)
        B=(3*a-1)/2+multiplier*beta
        m=t*A-B
        assert m>=0
        if previous is None:
            y=1/A
        else:
            h=previous-t
            assert h>0
            y=(h+m*y)/(m+h*A)
        previous=t
    return 1/y

def verify_pairs(lines,verifier,n):
    # The C++ executable accepts the first four fields, in millionths.
    data=''.join(' '.join(map(str,r[:4]))+'\n' for r in lines)
    result=subprocess.run([str(Path(verifier).resolve()),str(n)],input=data,
                          text=True,stdout=subprocess.PIPE,check=True)
    rows=result.stdout.splitlines()
    assert len(rows)==len(lines)
    for r,l in zip(rows,lines):
        w=r.split()
        assert len(w)==9 and w[4]=='PASS' and list(map(int,w[:4]))==l[:4]
        print(' '.join(w[:8]))

if __name__=='__main__':
    lines=[list(map(int,line.split())) for line in
           Path(__file__).with_name('schedule.txt').read_text().splitlines()]
    check_cubic()
    cost=compute(lines)
    assert cost<F(6333,1000)
    if len(sys.argv)==2:
        verify_pairs(lines,sys.argv[1],10)
        print("All weighted pair tests passed.")
    elif len(sys.argv)==1:
        print("Algebra only. The weighted pair tests are assumed.")
    else:
        raise SystemExit("usage: python3 combine.py [path-to-pairs]")
    print("Combined upper bound below",
          F(ceil_div(10**10*cost.numerator,cost.denominator),10**10))
