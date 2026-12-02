from itertools import combinations
def pow2(x):return x>=4 and x&(x-1)==0
def test4(S):
 a,b,c,L=S
 ap=b-a==c-b==L-c;p=3 if ap else 2
 e=sum((L-v)%2==0 for v in S[:3])
 return e<=2 and L+1<=p*3*(2*(e+1)+4*(e+2)) and any(pow2(u+v+1) for u,v in combinations(S,2))
