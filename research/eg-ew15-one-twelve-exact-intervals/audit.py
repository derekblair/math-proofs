from pathlib import Path
from collections import Counter
S=dict(zip('5679XYZ',(5,6,7,9,10,11,12)))
Q={l.split()[0]:int(l.split()[-1]) for l in Path('QUINTETS.log').read_text().splitlines()}
assert len(Q)==1829
D=set();count=Counter();masks={}
B=(0,2,1,4,3);req=((0,2),(0,1),(1,2),(0,0),(2,2))
lines=Path('SIGNATURES.log').read_text().splitlines()
for x in lines:
 key,w,*r=x.split();assert key=='SIG' and w in Q
 m,*p=map(int,r);groups=tuple((p[i],p[i+1]) for i in range(0,10,2))
 assert len(p)==10 and 0<=m<4 and w.count('Z')==1
 assert all(-6<=a<=x<=y<=b<=8 and 2*(b-a)<=S[t] and S[t]-2*(b-a)!=1 for (a,b),(x,y),t in zip(groups,req,w))
 assert groups[3][1]==0 and groups[4][0]==2 and m==(groups[0][0]<=-1)+2*(groups[0][1]>=3)
 D.add((w,m,groups));count[groups[w.index('Z')][1]-groups[w.index('Z')][0]]+=1
 masks[w]=masks.get(w,0)|(1<<m)
assert len(D)==len(lines) and Q=={w:masks.get(w,0) for w in Q}
for w,m,R in D:
 P=tuple((2-R[i][1],2-R[i][0]) for i in B)
 q=''.join(w[i] for i in B);s=((m&1)<<1)|((m&2)>>1)
 assert (q,s,P) in D
print('unique word-signature rows',len(D),'words with signatures',len(masks),'geometric keys',len({(m,R) for w,m,R in D}))
print('signatures by 12-face span',sorted(count.items()))
