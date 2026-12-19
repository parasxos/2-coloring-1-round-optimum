"""Short rational bounds for the roots, the height bounds and the face tests."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions")


def values(s):
    return map(Q, s.split())


def tree_root(r):
    return r**3 + 3*r - 1


def station(k, gamma):
    return (8-768*gamma)*k**3 - 9*k*k + 6*k - 1


def kappa(k):
    return k*(1-k)**2/4


def gamma(r):
    return (2+3*r*r)/384


# The cubic for u is decreasing in gamma for u>0.
# It increases with u through .421 at the construction value of gamma.
r = Q('.32218535462608559291147')
r1 = r + Q('1e-23')
assert tree_root(r) < 0 < tree_root(r1)
u = Q('.25462665056143069731744')
u1 = u + Q('1e-23')
assert station(u, gamma(r)) < 0 < station(u1, gamma(r1))
p = Q('.24115838508446285476')
assert p < (1-kappa(u1))/4 < (1-kappa(u))/4 < p + Q('1e-20')
assert Q('.00001945') < Q(94835,393216) - (p + Q('1e-20'))
assert Q(94835,393216) - p < Q('.00001955')
assert Q('.00001785') < Q(14714994317,497**4) - (p + Q('1e-20'))
assert Q(14714994317,497**4) - p < Q('.00001795')
assert gamma(r) > Q('.006019297417')
assert kappa(u) > Q('.035366')
for x in values('.254 .419 .42'):
    assert kappa(x) < Q('.035366')
assert Q(1)/Q('2.38')<Q('.421')
assert 3*(4-6*r1**2)>Q('9.75')
assert Q('9.75')*Q('.421')**2-18*Q('.421')+6>0
assert station(Q('.2546266'),gamma(r)) < 0 < station(Q('.2546267'),gamma(r1))
print('Roots, reported digits and tree minimum passed')

assert 8*gamma(r) > Q('.048154379336')
assert 8*gamma(r)-Q(1,24)-kappa(Q('.25463'))/8 > Q('.0020668')
assert max(Q('.09')**2/4,(Q('.22')**2+Q(1,12))/64)<Q('.0020668')
assert kappa(1/Q('3.90')) < Q('.03545')

# Lower bound for zero band width, in v=p-.33.
a = Q('.161') - Q('.1635')*Q('.33')
b = -Q('.1635')
p = Q('.33')
assert Q('.0020668') - a*a*(p*p+2*a/3) > Q('1e-6')
assert abs(2*a*b*(p*p+a)+2*p*a*a) < Q('4e-6')
assert -(a*a+4*p*a*b+b*b*(p*p+2*a)) > Q('.003')
assert abs(2*a*b + 2*p*b*b + 2*b**3/3) < Q('.021')
assert b*b < Q('.027')
z = Q('.11')
assert Q('.003')-Q('.021')*z-Q('.027')*z*z > 0
assert Q('1e-6') - Q('4e-6')*z > 0
P = Q('3.45')
assert Q('.07925')*P + Q('.08175') > (P-1)/(2*P)
assert Q('.07925') > 1/(2*P*P)


print('Empty-band height passed')

# Slopes, corners and end intervals in the missing-triangle estimate.
mu = Q(1,24)
for d in values('0 .185'):
    lam = (Q(3,16)-d/2)*mu
    assert 0 < lam <= Q(1,128)
    assert lam == mu*(Q('.2')-d/2-Q('1.2')*mu/4)
    h = Q('.28')
    assert h-lam/mu >= max(d,(1+h)*mu)
    h = Q('.2')
    assert (1-h)**3/16+h*lam < h*h
    for t in (Q(0), Q('1.225')-d/2):
        assert (lam/mu)*(6*(1+d)**2*(t+Q('.8')+d)-4) - t**2 > Q('.027')
print('Face charges and small rises passed')
