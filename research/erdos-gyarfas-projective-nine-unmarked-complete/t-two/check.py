from itertools import product
def hit(d,j):
    return any(2*d-j<=p<=3*d-2*j for p in [4,8,16])
assert all(hit(*a) for a in [(8,4),(9,5),(10,6),(10,7),(11,7),(11,8),
                              (12,9),(10,4),(10,5),(9,3),(9,4)])
R=[]
for hc,ho in product(range(3),range(2)):
    h=hc+ho
    for B,S,k,j in product(range(7),range(5),range(3),range(2)):
        used=2*B+3*S+2*hc+4*ho
        if used>12 or j>S or k>B+S or k==2 and (not 2<=B<=4 or j or ho):
            continue
        I=0 if h==3 or k==2 or (used==12 and S==0) else 2
        cap=4+2*B-S+2*I+h*(h-1)
        L=max(0,2-hc-j)
        for m in range(1,cap//7+1):
            for E in range(max(0,cap-7*m)//3+1):
                if 7*m+3*E>cap or k<2 and m<2 or min(m,E)<L or m+2*E<4-k+2*L:
                    continue
                R.append((hc,ho,B,S,k,j,m,E))
assert R==[(2,0,B,0,2,0,m,E) for B,m,E in
           [(2,1,1),(3,1,1),(4,1,1),(4,1,2),(4,2,0)]]
print(R)
print('T2 U9 SQUARE ARITHMETIC PASS')
