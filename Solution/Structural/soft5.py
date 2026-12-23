S = 10**8
tl,th=237758311,237758312
target = [32030270,19541924,4504065,4504065,19541924]
order = [0,1,4,2,3]

def check(L,U):
    for _ in range(4):
        for i,j in zip(order,order[1:]):
            U[j]=min(U[i],U[j])
        for i,j in zip(order[::-1],order[-2::-1]):
            L[j]=max(L[i],L[j])
        if any(x>y for x,y in zip(L,U)):return 0
        if sum(x**3 for x in L)*1000>48*S**3:return 0
        for i in order:
            j,k = i-1, (i+1)%5
            lo = S*(L[j]**2+L[k]**2)
            hi = S*(U[j]**2+U[k]**2)
            if min(x*(S*S-th*x) for x in (L[i],U[i]))>hi:return 0
            if 2*tl*L[i]<=S*S<=2*tl*U[i]:
                if S**4<4*tl*lo:return 0
            elif max(x*(S*S-tl*x) for x in (L[i],U[i]))<lo:return 0
            L[i]=max(L[i],(lo+tl*L[i]**2)//S**2)
            U[i]=min(U[i],(hi+th*U[i]**2+S**2-1)//S**2)
            if L[i]>U[i]:return 0
    if all(r-99990<=x<=y<=r+99990 for x,y,r in zip(L,U,target)):return 1
    return 2

def solve():
    stack=[([22*S//100]+[0]*4,[43*S//100]*5)]
    count=0;near=0
    while stack:
        L,U=stack.pop()
        t=check(L,U)
        count+=1
        if t==0:continue
        if t==1:near+=1;continue
        w,i=max((y-x,i)for i,(x,y) in enumerate(zip(L,U)))
        assert w>10
        m=(L[i]+U[i])//2
        R=L.copy();R[i]=m
        T=U.copy();T[i]=m
        stack.extend([(R,U),(L,T)])
    print(count,near)

from fractions import Fraction as F
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/"binary"))
from intervals import Interval,Q,ceil_div,exact,dec

if not __debug__:
    raise RuntimeError("assertions required")

def inverse_norm(A):
    M = len(A)
    X = [list(map(F,row))+[F(int(i==j)) for j in range(M)]
         for i,row in enumerate(A)]
    for i in range(M):
        d = X[i][i]
        assert d
        X[i] = [x/d for x in X[i]]
        for j in range(M):
            if j!=i:
                X[j] = [x-X[j][i]*y for x,y in zip(X[j],X[i])]
    assert all(X[i][j]==int(i==j) for i in range(M) for j in range(M))
    return max(sum(abs(x) for x in row[M:]) for row in X)

def enclose(x,r):
    return Interval(((x-r)*Q).__floor__(), ((x+r)*Q).__ceil__())

def local():
    a,b,c,t = map(F,[
        '0.320302702510208709984971715280619099064201091425265761',
        '0.195419249050660503753116138258912267457803303833627137',
        '0.045040651680613591797927515166522120546091286315848079',
        '2.377583111478150275059251283543563652535018306638585250'])
    r = F(1,10**43)
    assert F(tl,S)<t-r<t+r<F(th,S)
    assert 0<c-r<c+r<b-r<b+r<a-r<a+r<1
    A = a**4+2*b**4+2*c**4
    residual = [a-t*a*a-2*b*b,b-t*b*b-a*a-c*c,c-(t+1)*c*c-b*b,
                t*A-4*(2*a*a*b*b+2*b*b*c*c+c**4)]
    D = [[1-2*t*a,-4*b,0,-a*a],
         [-2*a,1-2*t*b,-2*c,-b*b],
         [0,-2*b,1-2*(t+1)*c,-c*c],
         [4*t*a**3-16*a*b*b,8*t*b**3-16*b*(a*a+c*c),
          8*t*c**3-16*c*(b*b+c*c),A]]
    assert max(map(abs,residual)) < r/10**7
    assert inverse_norm(D)<10**4
    u = [a,b,c,c,b]
    assert all(abs(x*S-w)<1 for x,w in zip(u,target))
    J = [[int(i==j)-2*x*(t if i==j else int((i-j)%5 in [1,4]))
          for j,x in enumerate(u)] for i in range(5)]
    assert inverse_norm(J)<40
    a,b,c,t = [enclose(x,r) for x in (a,b,c,t)]
    m = a*a*a+2*b*b*b+2*c*c*c
    assert m.u*1000<48*Q
    HD = exact(3).log()-exact(2).log()/3
    result = 2*HD+m.log()+2*t.log()
    print("soft endpoints in units of 10^-39",
          result.l*10**39//Q,ceil_div(result.u*10**39,Q))
    assert dec('0.43010').u<result.l<result.u<dec('0.43011').l

if __name__ == "__main__":
    local()
    solve()
    print("PASS")

