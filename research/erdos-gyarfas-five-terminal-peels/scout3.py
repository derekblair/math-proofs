from itertools import combinations,product
def D(x):return x>=4 and x&(x-1)==0
def model(S):
    a,b,L=S;delta={L-a,L-b};e=sum(x%2==0 for x in delta)
    ap=b-a==L-b
    p=2 if ap else 1
    if L+1>p*(len(S)-1)*(2*(e+1)+len(S)*(e+2)):return False
    if not(any(map(D,S)) and any(D(x+y+1) for x,y in product(S,repeat=2))):return False
    if a!=1 and not any(D(x+1) for x in S):return False
    if a==1 and 3 in S:return False
    return True
def generate():
 for S in combinations(range(1,52),3):
  if model(S):yield S
if __name__=='__main__':
 S=list(generate())
 print(len(S), 'profiles',sum(a==1 for a,b,c in S),sum(a==2 for a,b,c in S),sum(a>=3 for a,b,c in S))
 print(S)
