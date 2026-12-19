"""The two cut bounds and the cost of the band area."""
from area import R,q,grid,poly,check_poly

def height_geometry():
    def onset(v):
        p=v+q(.33)
        b=q(.161)-q(.1635)*p
        return q(.0020668)-b**2*(p**2+2*b/3)
    a,b,c,d,e=poly(onset,4)
    assert a>q(.000001) and abs(b)<q(.000004) and c>q(.003)
    assert abs(d)<q(.021) and abs(e)<q(.027)
    assert q(.003)>q(.021)*q(.11)+q(.027)*q(.11)**2
    P=q(3.45)
    hc=lambda P:q(.07925)*P+q(.08175)
    assert hc(P)>(1-1/P)/2 and q(.07925)>1/(2*P**2)
    assert q(.104)*P>hc(P)
    assert q(.04)*(q(.104)+q(.072)/6)>(R(1,16)+q(.02)**2)*q(.072)
    assert R(1,4)-1/(2*P)<q(.106)
    assert q(.104)**2*(q(.106)+2*q(.104)/3)<q(.0020668)
    assert 8*(q(.10356)+R(1,4))**2>1 and 8*(R(1,4)-q(.074))**2<1
    for s,target,floor in [grid(.08,.0799,.28),grid(.031,.0985,.21),grid(.022,.1007,.199)]:
        assert q(.103803)+q(.104)**3/3-q(.104)*s-s*s/q(.416)>target
        assert R(1,6)+q(1.5)*s>=floor
    p=q(2.4)
    assert hc(p)>max(q(.0799)*p+q(.08),q(.1007)*p+q(.022),q(.104)*p,q(.27))
    assert q(.1007)*q(2.232)+q(.022)<q(.27)
    A=R(25,162)-q(.0799)
    B=q(.1007)-R(1,11)
    assert q(.28)-q(.02)>A and B+q(.179)>R(3,16)
    for d in grid(0,1):
        assert (R(9,162)+q(.08)*(1-d)-A*(1+d))/(2*A)>q(.41)-q(1.04)*d
        assert (B*(1+d)+q(.022)*(1-d))/(R(3,16)-2*B)>q(.189)-q(.073)*d
        assert q(.7)-d/2>max(q(.41)-q(1.04)*d,q(.189)-q(.073)*d)
    def C1(d):
        b=(d+q(.25))/(2+4*d)
        return b+b*b/2
    def C2(d): return R(1,32)+1/(256*d*(1+2*d))
    assert C1(q(.034))<q(.142) and C2(q(.034))<q(.142)
    assert C2(q(.185))<q(.05)
    for a,b,lo,hi in (grid(.41,1.04,.034,.215),grid(.189,.073,.215,1)):
        def G(d):
            v=a-b*d
            return q(.7014)*v*v+(q(.1227)+q(.0787)*d)*v
        def H(d):return d*(G(d)-R(1,32))
        if lo==q(.034):
            assert G(lo)>q(.145)
            cc,bb,aa,k = check_poly(G)
            assert not k and max(bb,bb+2*aa*lo)<0
        _,_,j,k=check_poly(H)
        for d in [lo,hi]:
            assert G(d)>C2(d) and 2*j+6*k*d<0
            assert 1+2*(a-b*d)+d>q(1.56)
            assert 1+2*(a-b*d)+d<=q(2.232)
    for d in grid(.185,.65):
        def G(x):
            t=q(.185)+q(.375)*x
            return t*t/2+q(.104)*(1+2*t+x)*t
        a,b,c,k=check_poly(lambda x:G(x+q(.55)))
        assert c>0 and not k
        assert a+b*(d-q(.55))>C2(d)+(d-q(.185))**2/(2*d)

height_geometry()
print('Three factors, height tangents, C and additional charge passed')
