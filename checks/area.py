"""Exact checks for the unified comparison, with no external packages.
All displayed decimals are converted once from text to rationals.
"""
from fractions import Fraction as R

if not __debug__:
    raise RuntimeError('Assertions must be enabled')

def q(s):
    return R(str(s))

def grid(*values):
    return [q(x) for x in values]

def show(name, *values):
    print(name, *(format(float(z), ".12g") for z in values))

def harmonic(a,b): return a*b/(a+b)

def check_poly(f):
    """Cubic coefficients about zero by interpolation."""
    c = f(q(0))
    p = f(q(1))-c
    m = f(q(-1))-c
    b = (p+m)/2
    d = (f(q(2))-c-2*p-2*b)/6
    a = p-b-d
    for z in grid(-2, .5, 3):
        assert f(z) == c+z*(a+z*(b+z*d))
    return c,a,b,d

def check_bivar(f):
    """X rows, V columns, degrees <= 3, total degree <= 3."""
    def row(j):
        return check_poly(lambda v:check_poly(lambda x:f(x,v))[j])
    a = tuple(row(j) for j in range(4))
    assert all(a[i][j]==0 for i in range(4) for j in range(4) if i+j>3)
    for i in range(4):
        show(f'  X^{i}', *a[i])
    return a

def budget(y,d,n):
    return q(.00061)-q(.0021)*d+q(.059)*d*d if n else q(.00219)+q(.0275)*(d-q(.185))

def poly(f,n):
    """Newton interpolation on integer points through n."""
    data = [f(q(z)) for z in range(n+1)]
    answer,base = [q(0)]*(n+1),[q(1)]
    for i in range(n+1):
        for j,t in enumerate(base):
            answer[j] += data[0]*t
        data = [b-a for a,b in zip(data,data[1:])]
        base = [(a-i*b)/(i+1) for a,b in zip([q(0)]+base,base+[q(0)])]
    for x in grid(-1,.117):
        assert f(x)==sum(c*x**i for i,c in enumerate(answer))
    return answer

def univariate():
    low,high=grid(.32218535,.32218536)
    assert low**3+3*low<1<high**3+3*high
    assert high*q(3.1)<1
    def S(p,r):return (3*p*p-2*r*p-4+2*r/p+1/p**2)/48
    def slope(p,r):return (6*p-2*r-2*r/p**2-2/p**3)/48
    for p in grid(1.56,2.4):
        assert S(p,high)*(1-p*high)**2>q(.013)
    def B0(d):return (1-d**3)/24+q(.03545)*(1+d)**4/8-q(.048154379336)
    def V(d):return (1-d)**3/27-d*d/4
    def R0(d,n=0):return budget(0,d,n)-B0(d)
    def G(d,xi):
        return R0(d, int(xi>0))*(2*d+4*(1-d)**2/9+20*xi/9)-(V(d)+5*xi**2/9)**2
    assert V(q(.185))>0 and V(q(.25))==0
    lhs = poly(lambda d:G(d,q(.05)),6)
    rhs = grid(.000004,.00048,-.0046,.012,.01,-.005,-.004)
    assert all(a>b for a,b in zip(lhs,rhs))
    assert q(.0046)**2<4*q(.00048)*q(.012)
    assert q(.01)>q(.005)*q(.185)+q(.004)*q(.185)**2
    assert G(q(.185),q(0))>q(.000005)*(2*q(.185)+4*q(.815)**2/9)
    assert q(.03545)*q(1.5)*q(1.25)**2-q(.25)/4>0
    assert poly(lambda z:R0(z+q(.25)),4)[1]>q(.00069)
    a,b,c,d,e=poly(lambda z:R0(z+q(.6)),4)
    assert a>q(.000049) and abs(b)<q(.000102)
    assert c>q(.0069) and 0<d<q(.0134) and e>-q(.0045)
    assert q(.0069)>q(.0134)*q(.35)+q(.0045)*q(.4)**2
    assert q(.000049)>q(.000102)*q(.4)

def common_cost():
    low,mid,high=grid(2.4,3.1,3.45)
    def tangent(P,h1,h0,mode):
        u=(P-1)/2
        h=h1*P+h0
        if mode=='a':
            v=u*(1-2*h)/2-P*h*h/(2*u)
            s=(1-2*h)/4-u*h1+h*h/(4*u*u)-P*h*h1/u
        elif mode=='w':
            v=1-2*h-P*h*h/(u*u)
            s=-2*h1-(h*h+2*P*h*h1)/(u*u)+P*h*h/(u**3)
        else:
            v=1-(h/(1-h))**2
            s=-2*h*h1/(1-h)**3
        return lambda p:v+s*(p-P)
    for P in grid(1.56,2.4):
        assert tangent(q(2.35),q(.104),0,'a')(P)<q(.069)
        assert tangent(q(1.94),q(.104),0,'w')(P)<q(.25)
    assert 4<q(1.15)*(1+q(.866))**2 and q(.866)**2<q(.75)
    assert 1+q(.7)-q(.104)*low<=q(1.451)
    assert q(1.451)*q(1.15)*q(.069)**2<q(.008)
    l=q(.104)*q(1.56)
    assert harmonic((q(.588)*q(1.56)**2+2)/32,l*(1-l)/4)>q(.025)
    for d in grid(0,.185):
        assert budget(0,d,1)-q(.025)*d*d<q(.005)
    assert budget(0,q(.55),0)-q(.025)*q(.55)**2<q(.005)
    for P in (low,mid,high):
        assert tangent(low,q(.104),0,'a')(P)<q(.069)
        y=max(0,mid-P)
        u=(P-1)/2
        h=q(.07925)*P+q(.08175)
        m=q(.023)+q(.052)*y
        assert tangent(mid,q(.07925),q(.08175),'a')(P)<m
        assert tangent(q(2.79),q(.0985),q(.031)*q(.815),'a')(P)<m
        assert min(h,q(.104)*P)>=q(.099)*P+q(.012)
        for r in grid(0,.815):
            b=q(.0985)*P+q(.031)*r
            assert (q(1.59) if r else q(1.5))<u+P*b/u<q(2.26)
            # Derivative in u of u+(2+1/u)*(.197u+.0985+.031r).
            assert 1+q(.394)>(q(.0985)+q(.031)*r)/(u*u)
        assert tangent(q(3),q(.099),q(.012),'w')(P)<q(.096)-q(.19)*(P-3)
        assert tangent(q(3),q(.099),q(.012),'chi')(P)<q(.801)-q(.185)*(P-3)
        assert u/(1+u)>q(.489)+q(.132)*(P-3)
        assert min(h,q(.0985)*P+q(.031)*q(.815))>q(.327)-q(.095)*y
    assert q(.031)*q(2.26)<q(.071)
    assert q(1.225)/q(2.225)<q(.551) and high/q(2.225)<q(1.56)
    assert 2*q(.551)*q(.0594)*q(.06)<q(.004)
    assert q(.099)*low+q(.012)>2*q(.25)/3
    assert (q(.928)*low-1-q(.185))/2>q(.5)
    u=q(.21)
    assert q(.8888)**2<1-u
    assert 4/(1+q(.8888))**2<1+q(.61)*u and 2/(1+q(.8888))<1+q(.30)*u
    def w1(z): return q(.096)-q(.19)*z
    def c1(z): return q(.801)-q(.185)*z
    def k1(z): return q(.489)+q(.132)*z
    def A(z):return (1+q(.61)*w1(z))*(q(1.8)+z/2)-k1(z)
    def B(z):return (1+q(.3)*w1(z))*c1(z)*(R(7,3)+z*R(19,18))
    for f,bound in ((A,q(1.5)),(B,q(2.1))):
        _,a,b,c=check_poly(f)
        for z in grid(-.6,.45):
            assert q(0)<w1(z)<=q(.21)
            assert 2*b+6*c*z<0
            assert a+2*b*z+3*c*z*z>0
        assert f(q(.45))<bound
    assert q(2.1)**2/6+q(1.025)/4<1

def updated_bounds():
    # The manuscript uses the exact enlarged correction 1/16 and the
    # height increment .21δ in the area estimate.
    assert R(1,6)+q(1.5)*q(.031)>q(.21)
    assert (R(1,16)-q(.21)**2)*q(2.4)*q(.25)/q(1.4)<q(.01)
    assert q(.21)*q(1.59)-q(.01)-q(.06)>q(.25)
    assert q(.21)*q(1.5)-q(.01)>q(.25)
    assert q(1.56)*q(.069)/16<q(.01)
    assert q(.12)*q(.551)*q(.0594)<q(.004)

    assert q(.07925)*q(2.508)+q(.08175)>q(.104)*q(2.508)
    assert q(.023)+q(.052)*q(.7)==q(.0594)
    assert q(.0594)<q(.06)

if __name__ == '__main__':
    univariate()
    common_cost()
    updated_bounds()
    print('Area tangents, score estimates and moving-face bounds passed')
