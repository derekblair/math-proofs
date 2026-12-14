from itertools import product
from math import comb

def lifts(d,j):return any(2*d-j<=x<=3*d-2*j for x in (4,8,16))
assert all(lifts(d,j) for d,js in {
    6:[4,5],7:[6],8:[3,4,8],9:[4,5],10:[4,5,6,7],12:[8,9]}.items() for j in js)
A=lambda h:min(comb(h,2),5*h//2)
def bounds(Q,B,S,R,a,b,m,E):
    return 7*m+3*E<=-20+8*Q+2*(a+B)-S-4*R and 6*m+4*E<=-30+14*Q+2*S-2*R+2*a+b

rows0=[]
for h4,h5,B,S,R,m,E in product(range(7),range(2),range(14),range(10),range(6),range(6),range(13)):
    h=h4+h5
    if 4*h4+5*h5+2*B+3*S+5*R>27 or (not m and E):continue
    P=6+S+2*R+3*m+E
    if h>P or h<P and S+R+m<5:continue
    b=min(h*B,2*h4+5*h5+h)
    if bounds(0,B,S,R,A(h),b,m,E):rows0.append((h4,h5,B,S,R,m,E,P))
assert rows0==[(h4,h5,B,0,0,0,0,6) for h4,h5 in [(5,1),(6,0)] for B in (0,1)]

rows1=[]
for p,o,q,B,S,R,m,E in product(range(3),range(4),range(2),range(10),range(7),range(2),range(7),range(13)):
    h=p+o+q
    if o*q or 2*p+4*o+5*q+2*B+3*S+5*R>18 or 4*(p+o)+5*q+2*B+3*S+5*R+3>27 or (not m and E):continue
    P=4+S+2*R+3*m+E
    if h>P or h<P and S+R+m<4:continue
    b=min(h*B,2*(p+o)+5*q+h)
    if bounds(1,B,S,R,A(h),b,m,E):rows1.append((p,o,q,B,S,R,m,E,P))
assert rows1==[(p,o,0,B,0,0,0,0,4) for p,o,K in [(1,3,2),(2,2,3)] for B in range(1,K+1)]

rows2=[]
for d,s,B2,B3,B6,H3,H4,H5,H7,m,E in product(range(3),range(5),range(5),range(4),range(2),range(2),range(5),range(2),range(2),range(5),range(10)):
    h=d+s;B=B2+B3+B6;S=H3+H4+H5+H7
    if 2*d+s>4 or 2*s+2*B2+B3+2*B6+3*H3+2*H4+H5+3*H7>9:continue
    if 6+4*h+2*B2+3*B3+6*B6+3*H3+4*H4+5*H5+7*H7>27:continue
    if B6 and (B2 or B3>1) or H7 and S>1 or (not m and E):continue
    P=2+S+3*m+E
    if h>P or h<P and S+m<3:continue
    b=min((B3+B6)*h,2*h+B6*h)
    if not bounds(2,B,S,0,A(h),b,m,E):continue
    F=2+P+B+S+m
    if B and 6>=F or S and 7>=F or m and 9+(E+m-1)//m>=F:continue
    rows2.append((d,s,B2,B3,B6,H3,H4,H5,H7,m,E,P))
assert len(rows2)==26
assert all(m==E==0 and P==d+s and (not B2 or B2+B3+B6+H3+H4+H5+H7-1<6)
           for d,s,B2,B3,B6,H3,H4,H5,H7,m,E,P in rows2)
assert [(d,s,B3,H3,H4,H5,H7) for d,s,B2,B3,B6,H3,H4,H5,H7,m,E,P in rows2 if not B2]==[
    (0,2,3,0,0,0,0),(1,1,3,0,0,0,0),(1,2,2,1,0,0,0),(2,0,3,0,0,0,0)]
print('Nine-U T=0 integer relaxations:',len(rows0),len(rows1),len(rows2),
      '; after eliminating B2 in Q=2:',sum(not r[2] for r in rows2))
