"""One common quadratic for the enlarged proof with the cubic f bound."""
from area import R,q,grid,show,harmonic,check_poly,check_bivar,budget


def score(y,d,n,far):
    F=q(.0175)*y*y+q(.00525)*y-q(.000245)
    assert F+q(.035)*(q(.7)-y)*(y-q(.1))**2==(q(.049)-q(.035)*y)*y*y
    D=(d-q(.185))*(1-n)
    m=q(.023)+q(.052)*y+q(.071)*D
    lam=n*(q(.1875)-d/2)/24
    T=q(1.05)-(y+d)/2
    R0=T*T/2+(q(.327)-q(.095)*y)*T
    L=(1-far)*(T-q(.185)-q(.095)*n-q(.375)*d)*d*d/16
    return (F+(q(.054)-q(.011)*y)*d*d+L+lam*(R0-(1+d)**2/4-q(.22))
            -budget(0,d,n)-q(1.5)*m*m-q(2.1)*lam*m-lam*lam)


def common_quadratic():
    print('Narrow')
    p=check_bivar(lambda x,v:score(x+q(.12),v+q(.12),1,0))
    assert p[0][3]<0 and p[1][2]<0 and p[2][1]<0 and not p[3][0]
    assert p[2][0]+p[2][1]*q(.065)>q(.014)
    assert p[0][0]>q(.000117) and abs(p[0][1])<q(.000081) and abs(p[1][0])<q(.000078)
    assert p[0][2]+q(.065)*p[0][3]+q(.58)*p[1][2]>q(.0104)
    assert abs(p[1][1])<q(.009)
    r=q(.000117)-q(.000078)**2/(4*q(.0095))-q(.000081)**2/(4*q(.0059))
    assert r>q(.000116)
    show('Narrow manuscript lower bound',r)
    print('Middle')
    p=check_bivar(lambda y,v:score(y,v+q(.185),0,0))
    assert p[0][3]<0 and p[1][2]<0 and not p[2][1] and not p[3][0]
    assert p[0][0]>q(.000123) and p[0][1]>0 and p[1][0]>0
    assert p[0][2]+p[0][3]*q(.465)>q(.0447)
    assert p[2][0]>q(.0134)
    assert p[1][1]+q(.465)*p[1][2]>-q(.0464)
    assert 4*q(.0447)*q(.0134)>q(.0464)**2
    print('Far')
    p=check_bivar(lambda y,v:score(y,v+q(.65),0,1))
    assert [p[0][1],p[1][1],p[0][2],p[1][2]]==grid(.030768805,-.025376,.0464385,-.011)
    for j in (1,2):
        assert min(p[0][j],p[0][j]+q(.7)*p[1][j])>0
    a,b,c = p[0][0],p[1][0],p[2][0]
    assert [a,b,c]==grid(.0028859796625,-.00813584,.013444)
    assert a-b*b/(4*c)>q(.00165)
    show('Far lower bound',a-b*b/(4*c))
    assert a>q(.00288) and b>-q(.00814) and c>q(.01344)
    assert q(.00288)-q(.00814)**2/(4*q(.01344))>q(.0016)


def f_g():
    low,high=grid(.32218535,.32218536)
    p=q(2.8)
    S=lambda r:(3*p*p-2*r*p-4+2*r/p+1/p**2)/48
    slope=lambda r:(6*p-2*r-2*r/p**2-2/p**3)/48
    assert low**2*(S(high)+q(.3)*slope(high))>q(.04945)
    assert high**2*slope(low)<q(.03457)
    assert high*q(3.1)<1
    assert q(.049)-q(.035)*q(.7)==q(.0245)
    assert (q(.588)*q(2.4)**2+2)/32>q(.168)
    for y in grid(0,.7):
        P=q(3.1)-y
        h=q(.3189)-q(.099)*y
        assert min(q(.104)*P,q(.07925)*P+q(.08175))>=h
        assert h*(1-h)/4>q(.054)-q(.011)*y
        assert q(.099)*P+q(.012)==h
    assert harmonic(q(.168),q(.0463))>q(.036)
    assert q(.0245)>q(.7)*q(.185)**2
    assert q(.036)-q(1.09)/32-(R(1,32)**2)/(4*q(.7))>0


def displacement():
    assert q(.2)*q(.6075)-q(.327)/2-q(.225)*q(.25)>-q(.1)
    assert q(.168)-q(.01)-q(.09375)+q(.0463)-q(.075)>q(.0355)
    for lo,hi,b,n,far in [(0,.185,-.0035,1,0),(.185,.65,-.0039,0,0),(.65,1,.009,0,1)]:
        for d in grid(lo,hi):
            lam=n*(q(.1875)-d/2)/24
            D=(1-n)*(d-q(.185))
            L=(q(.75)*(q(.023)+q(.071)*D)-q(.004)*n+q(.425)*lam-q(.108)*d
                +(q(.6)*d-q(.09))/8-(1-far)*d*d/32)
            assert L>q(b)
    assert q(.0039)**2/(4*q(.0355))<q(.00011)


if __name__ == '__main__':
    common_quadratic()
    f_g()
    displacement()
    print('All combined checks passed.')
