"""Small independent symbolic checks of the score comparisons.
Rational sparse polynomials modulo rho^3+3rho=1. No project imports.
These test identities only, not the analytic premises or chamber signs.
"""
from fractions import Fraction as F
from collections import defaultdict

if not __debug__:
    raise RuntimeError("Enable assertions")

class P:
    def __init__(self,x=0):
        self.p = ({(x,):F(1)} if isinstance(x,str) else x if isinstance(x,dict)
                 else x.p if isinstance(x,P) else {():F(x)} if x else {})
    def __add__(self,x):
        z=self.p.copy()
        for m,c in P(x).p.items():
            z[m]=z.get(m,0)+c
            if not z[m]: del z[m]
        return P(z)
    __radd__=__add__
    def __neg__(self): return P({m:-c for m,c in self.p.items()})
    def __sub__(self,x): return self + (-x)
    def __rsub__(self,x): return -self + x
    def __mul__(self,x):
        z=defaultdict(int)
        def term(m,c):
            if m.count('rho')<3: z[m]+=c
            else:
                h=list(m)
                for _ in range(3): h.remove('rho')
                term(tuple(h),c)
                term(tuple(sorted(h+['rho'])),-3*c)
        for a,b in self.p.items():
            for e,f in P(x).p.items(): term(tuple(sorted(a+e)),b*f)
        return P({m:c for m,c in z.items() if c})
    __rmul__=__mul__
    def __truediv__(self,v): return self*(F(1)/v)
    def __pow__(self,r):
        assert isinstance(r,int) and r>=0
        z=P(1)
        for _ in range(r): z=z*self
        return z
    def diffzero(self,label):
        return P({tuple(x for x in m if x!=label):c for m,c in self.p.items() if m.count(label)==1})

count=0
def check(name,a,b=0):
    global count
    z=P(a)-b
    assert not z.p, (name,z.p)
    count+=1
def vars_(*labels):
    return [P(x) for x in labels]

rho=P("rho")
GT=(2+3*rho**2)/48    # 8 gamma_T
q,t,w,s,b,K,H,z,d,T,A,B,U,V,N,r,g=vars_(*'qtwsbKHzdTABUVNrg')
def binary(k,gg):
    return F(1,4)-k/12+k**2/4-k**3/4+(F(1,6)-2*gg)*k**4
def station(k,gg):
    return (8-96*gg)*k**3-9*k**2+6*k-1
def base(w):
    return w**2*(1-2*w)
def quartic(k,gg):
    u=(1-k)/2
    v=1-u
    return u*(1-u**2)-u**2*v**2+v**3*(1-v+k/3)+gg*k**4
def b0(w,k):
    return 3*w**4/8+k*((w-k)**3-k**3)/24
def F2(b,T,d,A):
    return T*(b**2*(b-T)+T*(T+d)*(b-T-d)-T*A+(b-T)**3)
def phi(d,T,A):
    return (1+d)*(1+d+T)**3/3-d*T**3/3-(d-A)*T**2/2
def jrho(K):
    return (1-K**2)*(K-rho)**2*(3-2*rho*K-K**2)/48

check('Construction at price one',1-2*quartic(K,g),binary(K,g))
check('Binary Euler identity',binary(K,g)-(F(1,4)-K*(1-K)**2/16),K*station(K,g)/48)
check('Binary N scaling', (1-binary(K,g))/2, b0(P(1),K)+g*K**4)
# Homogenize the recursive construction by multiplying by the fourth power of 2+rho-rho^2.
D=2+rho-rho**2
W=1-rho**2
S=D-W
check('Homogeneous recursive score',2*D**3/3+GT*2**4,
      2*W*(D**2-W**2)-W**2*S**2+S**3*(2-S+2*rho/3)+GT*(2*rho)**4)
check('Endpoint rescaling', (1-rho)*(1+rho), W)
Ax = P('Ax')
# F2 from actual pair differences.
L=b-T
check('F2 actual addition and complement',T*L*((T+d)**2+A)+T*b**2*(L-d)+T*b*(d*(L-d)-A)+T*L**3,F2(b,T,d,A))
check('Retained endpoint score',F2(1+d+2*T,T,d,A)+(1+d)**4/24+phi(d,T,A),
      b0(1+d+2*T,P(1))+F(1,24)-d**3/24-T*d**2/4-A*T**2/2)
# Moving-face and row identities.
p,h,beta=vars_('p','h','beta')
i=1-p
alpha=i+h
simple=beta*(i*(d-beta)-p*h)+alpha*p*(beta-h)
check('Face ordinary square',4*simple-d**2,p*(d+F(1,4)-(2+4*d)*h-(p-F(1,2)+d-2*h)**2)-i*(2*beta-d-p)**2)
check('Cubic chord',beta*(i*(d-beta)-p*h)+alpha*p*(beta-h-d),
      i*(beta-h-d)*(p-h-beta)-h*(h+d))
check('Row charge', simple, i*(p*(beta-h)-beta*(beta-d))-p*h*h)
check('Row slope', alpha, i*(1+h)+p*h)
# First lower bound after moving face.
V=1+d+T
NN=V+T
check('First moving floor',(3+g)*(NN**4-(1+d)**4)/8-F2(NN,T,d,A)-phi(d,T,A)+phi(d,P(0),A),
      T*(g*V*(V**2+T**2)-T*(T/3+d/2))+T**2*A/2)
# The single strip, band exterior, and one-sided derivative.
a=H-z/2
c=H+z/2
s=1+a
L=s+z
T=(N-1-z)/2
check('Strip increment',(1+z)*d*(L*(L-d)+z*s)-d*z*s*(L-d),
      phi(z,a,0)-phi(z,a-d,0)+3*d*z*z/16-d*(d-3*z/4)**2/3)
check('Truncated strip',d*(d-3*z/4)**2/3,(z**3-(z-d)*(4*d-z)**2)/48)
Q=P('Q')
i,j=vars_('i','j')
Y=c+j
baseout=z**3/40-Q-s**3/3+z*s**2/2-z**2*(H**2+19*H/16+(N+7)/32-z/12+z**2/8)
check('Enlarged exterior',z*(s**2+L**2)-phi(z,a,0)+(1-(1+z)**4-z**3)/24-(T+3*a)*z**2/16-Q+z**3/40,baseout)
e=P('eta')
Z=z-e
w=1-e
D=s-w+Z/2
scaled=w*Z**3/40-w**4*Q-w*s**3/3+w*Z*s*s/2+c*Z*(Y*(s-Y)-A+Z*Y)-Z**2*(D**2+19*w*D/16+(N+7)*w*w/32-w*Z/12+Z**2/8)
euler=(-z*z*(3+z)/40+4*Q-F(1,6)+H**3/12-H/4+c*(A+(s/2+z-Y)**2)+z*(N-3-2*H+2*H**2)/16
      +z*z*(2*N-5-z)/32)
check('Band derivative',scaled.diffzero('eta'),euler)
I0,MJ,wp=vars_('I0','MJ','wp')
extraM=z*(s**2+L**2-I0-z*Y)
extraJ=2*z*MJ-z*s*I0+z**2*(s**2-I0)+z**2*(L*(s-Y)-I0)+z**3*(L-Y)
check('Adjoining the band',(wp+z)*extraM-extraJ+2*z*MJ,
      wp*z*(s**2+L**2)+(L-wp)*z*(I0+z*Y))
check('Arm bound cubic',(s+z-Y)*Y*i+(s-a-i)*(a+i)*j-(a+i)*Y,i*j*(1-2*H-i-j)-a*c)
check('Face separation product',(alpha-h)*(beta-h-d)*(1-alpha-beta)-h*(h+d),
      -alpha*beta+(1+h+d-beta)*(alpha-h)*beta+(1+h-alpha)*(beta-h-d)*alpha)
# Work in original signed coordinates until the last lower bound.
D=P('D')
T0=1+2*H-K
qo=(T0+D)/2
Lamb=1-z
m0=K*(1-K)/2
P0=(jrho(K)+(H-m0)**2*((1-K)**2/4+(H+2*m0)/3)+(1-K**4)*(Q-GT)
    +(z**2*(N-3-F(4,5)*z-2*H+2*K**2+4*z*K/3)+(8*H*(K-H)+4*K*z+2*z**2)*(z-D)**2)/32)
for sign in [1,-1]:
    eps=(1+sign)//2
    t=(T0-sign*D)/2
    q=(T0+sign*D)/2
    F0,J0=t-c,q-c
    G=Lamb*(s*s-q*t)+F0*(q*(s-q)-Ax)+J0*t*(s-t)
    pay=Lamb**2-F0*J0
    ext=baseout+z*c*(qo*(s-qo)-eps*Ax)+z**2*c*qo
    md=-ext-c*G+c**2*pay
    identity=b0(1-z,K)+Q*K**4+P0+c*(F0+eps*z)*Ax
    check('Signed square, orientation '+str(sign),4*(q*t+z*qo),(T0+z)**2-(D-z)**2)
    check('Retained score, orientation '+str(sign),md,identity)
    # Negative control: swapping the original exterior table to the other side fails.
    other=baseout+z*c*((T0-D)/2*(s-(T0-D)/2)-(1-eps)*Ax)+z**2*c*(T0-D)/2
    wrong=-other-c*G+c**2*pay-identity
    assert wrong.p
    check('Wrong orientation defect '+str(sign),wrong,z*c*(D*(K-a)-sign*Ax))
    # Low-pair comparison and exact loss cancellation.
    check('Pair payoff, orientation '+str(sign),
          Lamb*((s-t-A)+(s-q-B))-(s-t-A)*(s-q-B),pay-J0*A-F0*B-A*B)
p=(1-K)/2
check('Zero-band diagonal factorization',
      F(1,3)+g+H**3/3-H*(K-H)*(p**2-D**2/4)-(1-binary(K,g))/2,
      (1-K**4)*(g-GT)+jrho(K)+(H-p*K)**2*(p**2+(H+2*p*K)/3)+H*(K-H)*D**2/4)
print('All',count,'identities verified. Two wrong-orientation controls rejected.')

# Explicit tests at positive band width in both orders. These are algebraic
# fixtures, not examples of optimizers satisfying the whole system of inequalities.
def evaluate(expr, values):
    out=F(0)
    for mon,coeff in expr.p.items():
        term=coeff
        for label in mon: term*=F(values[label])
        out+=term
    return out

for sign in [1,-1]:
    eps=(1+sign)//2
    table=baseout+z*c*(qo*(s-qo)-eps*Ax)+z**2*c*qo
    qo_wrong=(T0-D)/2
    wrong_table=baseout+z*c*(qo_wrong*(s-qo_wrong)-(1-eps)*Ax)+z**2*c*qo_wrong
    fixture={'H':'.109','z':'.005','K':'.32','D':str(F(sign,100)),'Ax':'.0001'}
    loss=evaluate(table-wrong_table,fixture)
    assert sign*loss>0
    # In the retained score replace (D-z)^2 by (D+z)^2.
    defect=(8*H*(K-H)+4*K*z+2*z**2)*z*D/8
    assert sign*evaluate(defect,fixture)>0
    assert evaluate(defect,fixture)==evaluate(
        (8*H*(K-H)+4*K*z+2*z**2)*((D+z)**2-(D-z)**2)/32,fixture)
    print('Positive width z=.005, ordered sign',sign,'incorrect-table defect',loss)
