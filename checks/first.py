"""Small rational checks for the passage to the enlarged problem. No third-party dependencies."""
from fractions import Fraction as R
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")

g = R(".035366")
def D(n):
    return (n-1)**2/4 - g*n**3

def dD(n):
    return (n-1)/2 - 3*g*n**2

def G(x):
    return g*((2*x+1)**4-1)/8 - x**3/3

def floor_margin(t):
    return t**2/2 - R(".048")*t*(t+R(".30"))

def forward_factor(v):
    return (v+1)/(3*v**2)

def other_factor(v):
    t = v/R("1.026")
    return (R("1.08")/t**2+1/t+R("2.052"))/(4*R(".976")**2)

def G_at(k, x):
    return k*((2*x+1)**4-1)/8 - x**3/3

def phi(d, h):
    return (1+d)*(1+d+h)**3/3-d*h**3/3-d*h**2/2

def polynomial_checks():
    # Rectangular interpolation checks. Each of the identities is at most
    # quartic in T,d and affine separately in k,A0,AX,OX,B,pi. Test five
    # distinct values in T,d and two in each other coordinate.
    for T,d in product([R(i,3) for i in range(5)], repeat=2):
        N, Q, c = 1+2*T+d, T+d, 1+T+d
        v, y = T+d/2, d/2
        L0 = T*(N**2*(N-T)+T*(T+d)*(N-T-d)+(N-T)**3)
        for k in (R(0), R(1)):
            C = (3+k)/8
            Qk = (1-(N-1)**3+3*k*N**4)/24
            W_const = -phi(d,T)+(1-(1+d)**4-d**3)/24-T*d**2/4-Qk
            assert W_const == L0-C*N**4
            floor = C*(N**4-(1+d)**4)-L0-phi(d,T)+phi(d,R(0))
            assert floor == G_at(k,v)-G_at(k,y)+T*d**2/4
            for A0, AX, OX, B, pi in product((0,1), repeat=5):
                A = A0+AX+OX
                j = T*Q-T*A-Q*B+pi
                estimate = C*N**4-T*(N**3+j)+T**2*N**2-(T**2+B)*(T*Q+A0)-T*c**3
                assert estimate+W_const == T**2*(AX+OX)-A0*B-T*pi
    print('Deletion, moving floor, and full-height W identities passed.')

def constant_checks():
    lo, hi = R('2.38'), R('3.94')
    assert R(1,2)-6*g*lo < 0
    assert D(hi)<0
    n = R('3.27')
    assert all(D(n)+dD(n)*(b-n)<R('.052') for b in (lo,hi))
    assert (hi-1)*(hi-3)/(4*hi)<R('.176')
    # Dual orientation.
    assert R('.746')/(R('.254')*R('1.16')) < R('2.54')
    assert R('.046')*R('2.54') < R('.117')
    assert R('.275')+R('.608')*R('.254')>R('.42')
    assert R('.117')/R('.254') < R('.47') < 1-R('.117')
    assert R('.046')+R('.117')/2 < R('.094')+R('.046')/2
    # Loss estimates.
    assert R('.052')*R('1.47')<R('.077')
    assert R('.048')*(R('1.47')+R('.077')/2)<R('.073')
    assert (1+R('.073')/2)**2 < R('1.08')
    for v,b in [('.69','1.61'),('1','1.14'),('1.25','1')]:
        assert other_factor(R(v))<R(b)
    assert 1-27*g < R('.213')**2
    assert 1+R('.5')/R('.69') < R('1.725')
    assert 2*R('1.725')*R('.213') < R('.954')
    assert 4*R('.954')*R('.787')>3
    assert forward_factor(R('.69')) < R('1.2')
    assert forward_factor(R(1)) == R(2,3)
    v,d = R('1.15'),R('.65')
    assert R('.046')*(v/d+R(1,2))<R('.105')
    assert R('.052')*(v/d+R(1,2))/(R('.954')*v**2)<R('.105')
    # Both resets, ordinary floor, and displacement of N.
    assert (1+R('.077'))**2/4<R('.30')
    assert floor_margin(R('.605')) == R('.1567313')
    assert floor_margin(R('1.165')) == R('.5966897')
    assert R('.185')*R('1.185')+R('1.17')**2/4==R('.56145')
    d=R('.034')
    beta=(d+R('.25'))/(2+4*d)
    assert max(beta+beta**2/2, R(1,32)+1/(256*d*(1+2*d)))<R('.142')
    for y in [R(0),R('.085')]:
        assert G(y)+R('.045')*(R('.28')-2*y)**2 < R('.00421')
    for v,b,lower in [('1','1.61','.02032'),('1.25','1.14','.00792')]:
        assert G(R(v)) > R(lower) > R('.00421')+R(b)*R('.052')**2
    assert R(1,40)-R(3,128)==R(1,640)
    assert 2-4*R('.176')==R('1.296')
    for d,c,loss in [(R('.077'),R('.25'),R(1)),(R('.17'),R('.5'),R(2,3))]:
        assert R('1.296')-loss > c
        assert d/(256*c)<R(1,640)
    print('Dual, clipping, reset, loss, and displacement constants passed.')

if __name__ == '__main__':
    polynomial_checks()
    constant_checks()
