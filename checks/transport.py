"""Independent exact algebra for the single maximization and both heights.
Ordinary polynomial interpolation. No package or project imports.
"""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError('Assertions must be enabled')


def phi(z, a):
    return (1 + z) * (1 + a + z)**3 / 3 - z * a**3 / 3 - z * a**2 / 2


def direct(s, z, N, b, A, Q):
    a, T, L, c = s - 1, (N - 1 - z) / 2, s + z, s - 1 + z
    I = b * (s-b) - A
    return (z * (s**2 + L**2) + c*z*(I + z*b) - phi(z,a)
            + (1 - (1+z)**4 - z**3) / 24 - (T + 3*a)*z**2 / 16 - Q + z**3/40)


# All three polynomial identities have degrees bounded separately by
# 4,4,1,2,1,1 in s,z,N,b,A,Q. The scaled direct identity has degree ≤4
# in e; the centered fourth-order derivative stencil is exact.
unit = tuple(map(F, range(5)))
for s, z, N, b, A, Q in product(unit, unit, unit[:2], unit[:3], unit[:2], unit[:2]):
    a, c, H, I = s - 1, s - 1 + z, s - 1 + z/2, b*(s-b) - A
    initial = direct(s,z,N,b,A,Q)
    gather = (z**3/40-Q - s**3/3 + z*s**2/2 + c*z*(I + z*b)
              - z**2*(H**2 + 19*H/16 + (N+7)/32 - z/12 + z**2/8))
    assert initial == gather
    def moved(e):
        w = 1 - e
        return w**4 * direct(s/w, (z-e)/w, N, b/w, A/w**2, Q)
    d = F(1,5)
    slope = (moved(-2*d)-8*moved(-d)+8*moved(d)-moved(2*d))/(12*d)
    euler = (-z**2*(3+z)/40+4*Q-F(1,6)+H**3/12-H/4+c*(A+(s/2+z-b)**2)
             + z*(N-3-2*H+2*H**2)/16+z**2*(2*N-5-z)/32)
    assert slope == euler
print('Exact envelope and Euler derivative passed')

# Three variables separately of degree ≤4.
for a,z,d in product(unit,repeat=3):
    s,L = 1+a,1+a+z
    Fz = 3*d*z**2/16 - d*(d-3*z/4)**2/3
    assert ((1+z)*d*(L*(L-d)+z*s) - d*z*s*(L-d)
            == phi(z,a)-phi(z,a-d)+Fz)
    assert d*(d-3*z/4)**2/3 == (z**3-(z-d)*(4*d-z)**2)/48
    N = 1+2*a+z
    low = a*(N**2*(N-a)+a*(a+z)*(N-a-z)+(N-a)**3)
    Q = (1-(N-1)**3+3*d*N**4)/24
    assert (low-(3+d)*N**4/8 == -phi(z,a)+(1-(1+z)**4-z**3)/24-a*z**2/4-Q)
    v,y = (N-1)/2,z/2
    H4 = lambda r: ((2*r+1)**4-1)/8
    assert ((3+d)*(1+z)**4/8-phi(z,F(0))+(1-(1+z)**4-z**3)/24-a*z**2/16-Q+z**3/40
            == -d*H4(v)+v**3/3+d*H4(y)-v*y**2/4+7*y**3/60)
    assert (96*Q-(8-N*(N-3)**2-3*N*z**2/4)
            == 12*N*(d*N**3-(N-1)**2/4+z**2/16))
print('Strip, truncation, full and empty face, and N derivative passed')

# Boundary and height constants.
g,hi,zmax = map(F,('.035366','.131','.185'))
ymax = zmax/2
H4 = lambda v: ((2*v+1)**4-1)/8
G = lambda v: g*H4(v)-v**3/3
Gp = lambda v: g*(2*v+1)**3-v**2
Gpp = lambda v: 6*g*(2*v+1)**2-2*v
v0, v1, v2, v3 = map(F, (".69","1","1.46","1.47"))
assert Gpp(v0)<0 and Gpp(v1)<0 and Gpp(v2)>0
assert min(G(v0),G(v1)) > F(".02032")
assert Gp(v1)+F(".15")*(v2-v1)>0>Gp(v2)
assert min(G(v1)-F(".075")*(v2-v1)**2, G(v2), G(v2)+Gp(v2)*(v3-v2))>F(".00203")
Y=F(".0925")
assert -F(".02032")+g*H4(Y)+7*Y**3/60 < -F(".01")
assert F(".365")-3*g-(4*g+F(7,60))*Y-(2*g+F(5,24))*Y**2 > F(".23")
assert -F(".00203")+g**2/(4*F(".23")) < -F(".00067")
assert F(".185")**3/48 < F(".00014")
assert (F("2.38")-1-F(".185"))/2 > F(".5")
n=F('3.94')
assert (n-1)**2/8 - g*n**3/2<0
assert F(1,8)+zmax**2/6<hi
for H in unit:
    assert 27*H**2-(1-2*H)**3 == (8*H-1)*(1+H)**2
for n,z in product((F('2.38'),F('3.90')),(F(0),zmax)):
    assert ((8-n*(n-3)**2)/24-F(1,6)-hi/4+z*(n-3-2*hi)/16
            +z*z*(n-5-z)/32-z*z*(3+z)/40)>F('.002')
for z in (F(0),zmax):
    assert (F('.9')-2*hi+2*hi**2)/4+z*(F('2.8')-z)/8-z*(3+z)/10>F(1,6)
assert 16*F('.048154379336')-F(2,3)>F('.103803')
assert F('.103803')+F('.1038')**3/3>F('.104')
z=F('.072')
for t in (F(0),F('.015')):
    assert (F('.104')+t+z/6)**2-z*z/16==F('.013132')+F('.232')*t+t*t
    assert 108*(F('.013132')+F('.232')*t+t*t)>(F('1.12')+F('6.5')*t)**3
assert F('.104')/3+zmax*(F(1,18)-F(1,8))>0
assert F('.608')*4*F('.044')*10>1
assert F(1,8)+z**2/6<F('.127')
print('Edge, derivative, width and height constants passed')

# Compare the final trial to the actual child score, using only the low count.
for T,d,N in product(unit,repeat=3):
    v = (N-1-d)/2
    l = v-T
    b = 1+2*T+d
    L = T*(b**2*(b-T)+T*(T+d)*(b-T-d)+(b-T)**3)
    Z0 = L - 3*b**4/8 - ((b-1)**3-1)/24
    W0 = -phi(d,T)+(1-(1+d)**4-d**3)/24-(v+3*T)*d**2/16
    assert W0 == Z0-l*d**2/16
assert (F('.928')*F('2.4')-1-F('.185'))/2>F('.5')
assert F('.9')-F('.8')*F('.072')>F('.842')
assert F('.842')-2*F('.127')==F('.588')
print("Final trial identity and cutoff passed")

assert F('.019') > ymax**2/4
for a,z,mass in product(unit,repeat=3):
    s,L = 1+a,1+a+z
    # Terms containing d_0 and r_0 are common to both forms.
    raw = (1+z)*(L**2-mass)+z*(mass-a*s)
    assert raw == ((1+z)*L**2-z*a**2-z*a)-mass
print('Direct face derivative and one-sided N bound passed')

# New one-maximizer comparison. U denotes 8γ_T.
for N, eta, U in product(unit[1:]+(F(5),), unit[:2], unit[:2]):
    k = 1/N
    BT = F(1,4)-k/12+k**2/4-k**3/4+(F(1,6)-2*U)*k**4
    Q = (1-(N-1)**3+3*eta*N**4)/24
    assert Q == U + N**4*(BT-F(1,4))/2 + N**4*eta/8
assert 1/F('2.38')<F('.421')
assert F('9.75')*F('.421')**2-18*F('.421')+6>0
assert 3*(4-6*F('.323')**2)>F('9.75')
assert 1/(1-2*F('.29'))>F('2.38')
assert 1/F('.25462')<F('3.94')
assert F('.048154379336')-F(1,24)-F('.25463')*(1-F('.25463'))**2/32>F('.0020668')
assert 96*(F(5,108)+F(1,256))<F('4.81945')<F('4.841')
for n in (F('2.38'),F('3.90')):
    assert 8-n*(n-3)**2 >=F('4.841')
assert F('2.9')**2/(4*F('3.9')**3)<F('.03545')
for a,i,j in product(unit,repeat=3):
    p=(i+j)/2
    K=1-2*p
    assert p*p*(K-2*a)-a**2 == (p+a)*(p*K-a)
    s=1+a
    assert s**3/3-a*s**2+a**2*(1-i*j)==F(1,3)-a**2*(i*j+2*a/3)
print('Single maximizer comparison, deletion, and constants passed')

# Height and the two pinned sections
low=F('.104')
for z in (F(0),F('.072')):
    h=low+z/6
    assert h-z/2>=F('.08')
    assert h*h-z*z/16>F('.0108')+F('.03')*z
    assert 27*(low+2*z/3)*(F('.0108')+F('.03')*z)>F('.72')*z
assert 27*(2*(F('.0108')+F('.03')*z)/3+(low+2*z/3)*F('.03'))<F('.72')
assert (1-low)**3 < F('.72')
print('Support comparison passed')
