"""Independent exact sums over label words for the enlarged problem."""
from itertools import product

if not __debug__:
    raise RuntimeError('Assertions must be enabled')

def moments(weights, rule):
    labels = range(len(weights))
    mass = sum(weights[i]*weights[j]*weights[k] for i,j,k in product(labels, repeat=3)
               if rule(i,j,k))
    pairs = sum(weights[i]*weights[j]*weights[k]*weights[l]
                for i,j,k,l in product(labels, repeat=4)
                if rule(i,j,k) and rule(j,k,l))
    return mass, pairs

def score(weights, price, rule):
    m,j = moments(weights, rule)
    return price*m-j

# Work at 100 times unit scale, so all arithmetic is integral.
w = 100
band = (8, 9)
z = sum(band)
domain = (65, 45)
s = sum(domain)
L = s+z
a = s-w
c = a+z
count = 0
for mask in range(256):
    def core(i,j,k):
        return mask >> (4*i+2*j+k) & 1
    # The sole possible nonempty I here is {(0,1)} at beta=65.
    for cut, full in ((0,False),(1,False),(1,True),(2,False)):
        if full and not all(core(i,0,1) for i in range(2)):
            continue
        def k(i,j,m):
            if j < 2:
                if i >= 2:
                    return 1
                if m >= 2:
                    return not (full and (i,j)==(0,1))
                return core(i,j,m)
            if m < 2:
                return 0
            return i >= cut
        beta = sum(domain[:cut])
        area = domain[0]*domain[1] if full else 0
        test = score(domain+band, w+z, k)
        assert test == score(domain, w-z, core)+w*z*(s*s+L*L)+c*z*(area+z*beta)
        # Fill the original low interval with its prescribed decisions.
        weights = (a,)+tuple(reversed(domain+band))
        def parent(i,j,m):
            if i==0:
                return j<3 and m>=3
            if m==0:
                return j==0
            if j==0:
                return 1
            return not k(4-i,4-j,4-m)
        N = sum(weights)
        low = a*(N*N*(N-a)+a*(a+z)*(N-a-z)+(N-a)**3)
        assert score(weights,N,parent)==test+low
        count += 1
print(count, "band decompositions and ordinary parent anchors passed")

# Check an added strip against each possible free entry separately,
# its complement and further deterministic choices of subsets.
trials = crossing = 0
for domain in ((47,50),(65,45)):
    old = domain+band
    old_s = sum(domain)
    free = [(i,j,k) for i,j,k in product(range(4),repeat=3)
            if not ((i>=2 and j<2) or (j>=2 and k<2))]
    masks = [0,(1<<len(free))-1]
    masks += [m for j in range(len(free)) for m in (1<<j, masks[1]^(1<<j))]
    masks += [(j*0x9E3779B97F4A7C15) & masks[1] for j in range(1,21)]
    for mask in masks:
        ones = {word for j,word in enumerate(free) if mask>>j & 1}
        def inner(i,j,k):
            return i>=2 and j<2 or (i,j,k) in ones
        m0,j0 = moments(old, inner)
        for width in (4,8,12,17):
            def added(i,j,k):
                if min(i,j,k)>0:
                    return inner(i-1,j-1,k-1)
                return (j==0 and k>0) or (i>=3 and j<3 and k==0)
            s = old_s+width
            L = s+z
            a = s-w
            m1,j1 = moments((width,)+old, added)
            assert m1-m0 == width*(L*(L-width)+z*s)
            assert j1-j0 == width*z*s*(L-width)
            def phi6(x):
                return 2*(w+z)*(w+x+z)**3-2*z*x**3-3*w*z*x**2
            assert 6*((w+z)*(m1-m0)-(j1-j0)) == (
                phi6(a)-phi6(a-width)+w*width**2*(3*z-2*width))
            trials += 1
            crossing += a-width<0
print(trials, "strip counts passed, including", crossing, "crossing the zero edge")
