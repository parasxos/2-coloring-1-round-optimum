"""Exact arithmetic for the long band, 13/20 <= d <= 1.

Run with python3 -B long_band.py. Only the standard library is needed.
Each identity below has degree at most three in each variable after
selecting its polynomial branch. Four distinct values per variable suffice
by repeated univariate interpolation. The inequalities use explicit bounds
on coefficients, extrema or endpoints, with no sampling of their interiors.
"""

from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O so assertions are enabled")
assert __debug__

d0, u0 = Q(13, 20), Q(21, 200)
grid = tuple(map(Q, range(4)))

# Bound A/d by using A <= .046 Q_band up to the split and the product
# constraint above it. For fixed d, (v+d/2)/v^2 decreases for v > 0.
split = Q("1.15")
ratio = split/d0 + Q(1, 2)
assert Q(".046")*ratio < u0
assert Q(".052")*ratio/(Q(".954")*split**2) < u0

# The moving chord retains the factor i. For beta >= d the corrected
# rows have three branches. Both uncorrected rows contain i*m*(d-m),
# of which the positive part is removed.
for p, h, m, d in product(grid, repeat=4):
    i, alpha = 1-p, 1-p+h
    assert alpha == i*(1+h) + p*h
    base = i*m*(d-m) - p*h*m
    x = m-h-d
    # m >= h+d
    assert base + alpha*p*x == i*x*(1-d-2*h-i-x)-h*(h+d)
    # m >= h with m >= d or m <= d respectively
    assert base + alpha*p*(m-h) == i*(p*(m-h)-m*(m-d)) - p*h**2
    assert base - i*m*(d-m) + alpha*p*(m-h) == i*p*(m-h) - p*h**2
    # The upper row estimate uses v=(m-d)_+ and v*(p-v) <= p^2/4.
    v = m-d
    assert p**2/4 - v*(p-v) == (v-p/2)**2
    assert d - i*(d+p/4) == p*(d-Q(1, 4)+p/4)
assert d0 >= Q(1, 4)
# After division by d the left side decreases and the right side increases.
assert (1-d0)**3/(27*d0) + u0 < 3*d0/16

# For beta=x<d, m>=h and ell=min(p,u), the dropped terms are nonnegative.
for p, h, m, ell in product(grid, repeat=4):
    i, alpha = 1-p, 1-p+h
    row = -p*h*m + alpha*ell*(m-h)
    assert ell*(m-h-h**2) - row == (p-ell)*h*m + p*ell*(m-h)

for d, h, x, u in product(grid, repeat=4):
    a, c = 3*d/4, 3*d**2/16
    assert c == a**2/3
    # x <= a, with first min(x,h)=x and then min(x,h)=h.
    z = a-x
    assert x*(d-x)-2*x*z/3 == c-z**2/3
    F = x*(d-x)-2*h*z/3
    W = c-z**2/3+(a-h)**2/6
    y = x-(a+h)/2
    assert F-W == -2*y**2/3
    bracket = (d*(24-15*d)/64 - (Q(1, 2)-d/8)*h - 13*h**2/12
               + (1-d/4+h/3)*y)
    assert (1-u)*F + u*(x-h-h**2) - W == u*bracket - (Q(2, 3)-u)*y**2
    # x >= a, so z=0. The second entry decreases for x >= max(a,h).
    assert c-x*(d-x) == (x-a)*(x-d/4)
    assert 1-d/4+a/3 == 1
    assert Q(".15")-d*(24-15*d)/64 == 15*(d-Q(".8"))**2/64
    assert ((Q(".3")-h)*(Q(".675")+h)
            == Q(".2")-3*h/8-h**2+Q(".0025"))
assert u0 - (1-u0)*d0/2 < 0
assert 1-Q(1, 4) > 0
assert u0/(4*(Q(2, 3)-u0)) < Q(1, 20)
assert Q(".15") + Q(1, 20) == Q(".2")
assert Q(1, 2) - Q(1, 8) == Q(3, 8)
assert Q(13, 12) >= 1

# Tonelli cancels the z^2/3 term. Integrate the remaining positive parts.
assert Q(3, 4)**3/18 == Q(3, 128)
r, s = Q(".3"), Q(".675")
cost = r*r*s/2 + r**3/6
assert cost == Q(279, 8000)
assert cost/d0 == Q(279, 5200) < Q(".055")
print("Long band identities and numerical bounds passed.")
