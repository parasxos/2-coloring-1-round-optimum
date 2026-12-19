"""Exact arithmetic for the scalar comparison at d >= .17.

Run with python3 -B scalar.py. The checks use only the standard library.
Each polynomial identity has degree at most four in each variable on
the indicated branch. Equality on five distinct values of each variable
proves the identity by repeated univariate interpolation. For inequalities
we use coefficient signs and analytic endpoint or tangent bounds.
"""

from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O so assertions are enabled")
assert __debug__

g = Q(".035366")
v0, v1, center = Q(".69"), Q("1.47"), Q("1.46")
d0, d1, d2, a = map(Q, (".17", ".25", ".65", ".185"))
grid = tuple(map(Q, range(5)))


def D0(v):
    return v**2 - g*(1+2*v)**3


def slope(v):
    return 2*v - 6*g*(1+2*v)**2


def curvature(v):
    return 2 - 24*g*(1+2*v)


def H(v):
    return ((1+2*v)**4-1)/8


def G(v):
    return g*H(v)-v**3/3


def R(d):
    return g*H(d/2)-d**3/24


def p(d, start):
    return Q(".00203") - R(d) + (center-start-7*d/8)*d**2/16 - 5*d**4/384


def coefficients(f, t):
    """Return the coefficients of f(t+x) by Newton interpolation at 0,...,4."""
    values = [f(t+x) for x in grid]
    result = [Q(0)]*5
    basis = [Q(1)]
    for j in range(5):
        for k, c in enumerate(basis):
            result[k] += c*values[0]
        values = [y-x for x, y in zip(values, values[1:])]
        # binom(x,j+1) = (x-j) binom(x,j)/(j+1)
        basis = [(y-j*z)/(j+1) for y, z in
                 zip([Q(0)]+basis, basis+[Q(0)])]
    for x in grid:
        assert sum(c*x**k for k, c in enumerate(result)) == f(t+x)
    return result


# Low count and moving face. Subtract the ordinary integral Td^2/4.
for v, d, A in product(grid, repeat=3):
    T, upper, N = v-d/2, v+d/2, 1+2*v
    low = T*(N**2*(N-T)+T*(T+d)*(N-T-d)-T*A+(N-T)**3)
    phi_change = ((1+d)*((1+d+T)**3-(1+d)**3)/3
                  - d*T**3/3 - (d-A)*T**2/2)
    floor = (3+g)*(N**4-(1+d)**4)/8 - low - phi_change
    assert R(d) == G(d/2)
    assert floor - T*d**2/4 == G(v)-R(d)+T**2*A/2
    assert T*(1+upper) == v*(v+1)-d*(2+d)/4
    for start in (a, Q(0)):
        assert (T-start)*d**2/4 - 3*(T-start)*d**2/16 - 3*d**3/128 == (
            v-start-7*d/8)*d**2/16

# At xi=0 the denominator increases and V decreases until it vanishes.
assert Q(1, 32)+1/(256*d0*(1+2*d0)) < Q(".049")
assert 2-Q(8, 9) > 0
assert ((1-d0)**3/27-d0**2/4)**2/(2*d0+4*(1-d0)**2/9) < Q(".00031")
assert (1-d1)**3/27 == d1**2/4

# D0 denotes D_g(1+2v), which bounds D_kappa(N) from above.
# Product loss. D0 is concave and its tangent at N=3.27 lies below .052.
assert curvature(v0) < 0
t = (Q("3.27")-1)/2
for end in (v0, v1):
    assert D0(t)+slope(t)*(end-t) < Q(".052")
assert g*27 > Q(".954")
r = 1-g*27
assert r == Q(".045118") < Q(".213")**2
assert 1+1/(2*v0) < Q("1.725")
assert 2*Q("1.725")*Q(".213") < Q(".954")
assert 1-Q(".213") == Q(".787")
assert 4*Q(".954")*Q(".787") > 3
assert (1+v0)/(3*v0**2) < Q("1.2")
assert (Q(1)+1)/3 == Q(2, 3)

# v >= 1. The coefficient of A is nonnegative in both ranges.
assert (1-d2/2)**2/2 > Q(".049")+(d2-a)**2/(2*d2)
assert Q(1, 8) > Q(".055")
constant, linear, quadratic, xmax = map(Q, (".0013", ".341", "-.53", ".46"))
assert xmax == center-1
assert D0(center) < constant and -slope(center) < linear
assert curvature(center)/2 == Q("-.66361664")
assert 8*g == Q(".282928")
assert curvature(center)/2 + 8*g*xmax < quadratic
assert linear+quadratic*xmax > 0
for x in grid:
    assert D0(center-x) == D0(center)-slope(center)*x+curvature(center)*x**2/2+8*g*x**3
    assert G(center-x) == (G(center)+D0(center)*x-slope(center)*x**2/2
                      + curvature(center)*x**3/6 + 2*g*x**4)
assert G(center) > Q(".00205") and D0(center) > Q(".00128")
assert -slope(center)/2 > Q(".17") and curvature(center)/6 > -Q(".222")
assert 2*g > Q(".07")
assert Q(".00205")-2*constant**2/3 > Q(".00203")
assert Q(".00128")-4*constant*linear/3 > 0
assert Q(".07")-2*quadratic**2/3 < 0
for x in (Q(0), xmax):
    assert Q(".17")-Q(".222")*x+Q(".07")*x*x-2*(linear+quadratic*x)**2/3 > Q(".075")
assert slope(center) < 0
assert G(center)-(v1-center)*constant > Q(".00204")
assert Q(".00204")-2*constant**2/3 > Q(".00203")

# Complete the square in (1.46-v)_+. Both quartics have p''' < 0 at d >= 0.
assert 1/(4*Q(".075")*16**2) == Q(5, 384)
for start in (a, Q(0)):
    terms = coefficients(lambda d: p(d, start), Q(0))
    assert terms[3] < 0 and terms[4] < 0
middle = Q(".21")
assert 2*coefficients(lambda d: p(d, a), d1)[2] > Q(".04")
pm, slope_m = coefficients(lambda d: p(d, a), middle)[:2]
assert pm > Q(".00034") and abs(slope_m) < Q(".00007")
assert Q(".00034") - Q(".00007")*max(middle-d0, d1-middle) > Q(".00033")
assert Q(".00033") > Q(".00031")
assert coefficients(lambda d: p(d, a), d1)[1] > 0
assert min(p(d1, a), p(d2, a)) > Q(".00038")
assert coefficients(lambda d: p(d, Q(0)), d2)[2] < 0
assert min(p(d2, Q(0)), p(Q(1), Q(0))) > Q(".0009")

# v <= 1. D0 increases, so G is concave. Use D0 <= r*v^2 twice.
one, cut = Q(1), Q(7, 8)
assert slope(one) > 0
assert G(v0) > G(one) > Q(".02032")
assert v0-d2/2 == Q(".365") and Q(".365")**2/2 > Q(".049")
assert 2*r**2/3 < Q(".0014")
for d in grid:
    assert (1+d)**3-8*d**2 == (1-d)*(1+4*d-d**2)
    assert (1+d)**3-27*d/4 == (2*d-1)**2*(d+4)/4
assert 4*g-Q(1, 8) > 0
assert R(d2) < Q(".017")
assert Q(".02032") > Q(".017")+Q(".0014")+Q(".00031")

# d >= .65. Check the derivative of J on its two branches.
assert (cut-Q(".5"))**2/2 > Q(".055")
assert Q(".046")*(cut+Q(".5")) < Q(".064")
for v in grid:
    for corrected in (False, True):
        def J(d):
            return R(d) - ((v-7*d/8)*d**2/16 if corrected else 0)
        terms = coefficients(J, Q(0))
        for d in grid:
            derivative = sum(j*terms[j]*d**(j-1) for j in range(1, 5))
            expected = g*(1+d)**3/2 + (5*d**2/128-v*d/8 if corrected else -d**2/8)
            assert derivative == expected
assert (4*g-Q(1, 8))*d2**2 > Q(".001")
assert (27*g/8+5*d2/128-Q(1, 8))*d2 > Q(".001")

# Product loss at this end. Use the tangent to the convex cubic at .8.
assert r**2/3 < Q(".001")
for d in grid:
    assert Q(".75")-d*(2+d)/4 == (1-d)*(3+d)/4
t = Q(".8")
assert 6*Q("1.38")*v0-2 > 0
for v in (v0, one):
    assert (Q("1.38")*t**3-t**2-t+Q(".75")
            + (3*Q("1.38")*t**2-2*t-1)*(v-t)) > 0
assert Q("1.38")/3 == Q(".46")


def K(v):
    area_loss = Q(".064")*max(0, Q(".055")-(v-Q(".5"))**2/2)
    return G(v)-Q(".46")*D0(v)**2-R(one)+max(0, v-cut)/16-area_loss


# On the left of the cut both smooth branches are concave. Their
# minimum is concave as well. On the right K increases.
assert Q(".145") <= slope(cut) <= Q(".146")
assert D0(cut) < Q(".031") and D0(one) < Q(".046")
assert -Q(".335") <= curvature(cut) < curvature(v0) < 0
assert -Q(".145")+Q(".92")*Q(".031")*Q(".335")+Q(".064") < 0
assert Q(1, 16)-Q(".046")*(1+Q(".92")*Q(".146")) > 0
assert K(v0) > Q(".0009")
assert K(cut) > Q(".000038")
print("Scalar identities and numerical bounds passed.")
