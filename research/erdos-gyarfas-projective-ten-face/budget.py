from itertools import combinations_with_replacement, product
from collections import Counter

def exact():
    best=0
    for total in range(3,22):
        for seq in combinations_with_replacement((5,6,7,9,10),total):
            if seq[-1]!=10: continue
            t=seq[-1]+seq[-2]
            if total+9>seq[0]+t: continue
            n=Counter(seq)
            if sum(int(total>k+5)+int(total>k+8) for k in seq if k<9)>9*n[9]+10*n[10]: continue
            ceilings={k:n[k]*min(k-2,k+t-9-total) for k in (6,7,9,10)}
            c6,c7,c9,c10=(ceilings[k] for k in (6,7,9,10))
            for c,h in product(range(c10+1),repeat=2):
                if c+h>c10: continue
                z=max(0,c+2*h-c10)
                for a,b in product(range((c6+2*h)//5+1),range(min(c7,c9)//2+1)):
                    p=a+b+c
                    curv=n[5]+p-n[7]-3*n[9]-4*n[10]-6
                    for l in range(curv+1):
                        if (curv-l)%3 or h+2*b>c7+7*l: continue
                        m=(curv-l)//3
                        h0=0
                        while 2*h0+2*b+z<=c9+9*m and 5*p+2*h0+h<=c6+c7+7*l+c9+9*m+c10 and 5*p+2*h0<=c6+h+c7+c9+9*m+c10:
                            best=max(best,2*(total+p+h+h0+l+m)-2)
                            h0+=1
    assert best==42
    print("maximum relaxed order",best)
exact()
