import pickle,sys
sys.argv=['x']
from gen9 import *
D=pickle.load(open('trees.pkl','rb'))
cnt=[0]
def ndc(A,R7,R6,k,v,S,T,R):
    cnt[0]+=1
    if k==0: return
    b=1<<v; r7,r6=R7[v],R6[v]
    if indOK(A,v,R): ndc(A,R7,R6,k-1,v+1,S,T,R|b)
    if (r7&S)==0 and (r6&T)==0: ndc(A,R7,R6,k-1,v+1,S|b,T,R)
    if (r7&T)==0 and (r6&S)==0: ndc(A,R7,R6,k-1,v+1,S,T|b,R)
    if (r7&S)==0 and (r6&T)==0 and (r7&T)==0 and (r6&S)==0: ndc(A,R7,R6,k-1,v+1,S|b,T|b,R)
res=[]
def walk(r,t,A,F,path):
    k=t[0]
    if k=='F': walk(r,t[2],A,add(F,t[1][0],t[1][1]),path)
    elif k=='inc': walk(r,t[3],add(A,t[1],t[2]),F,path)
    elif k=='exc': walk(r,t[3],A,add(F,t[1],t[2]),path)
    elif k=='S': walk(r,t[3],add(A,t[1],t[2]),F,path+'i'); walk(r,t[4],A,add(F,t[1],t[2]),path+'x')
    elif k=='qh':
        R7,R6,w7,w6,a=qhdata(A,t[1]); cnt[0]=0; ndc(A,R7,R6,9,0,0,0,0); res.append((cnt[0],len(w7)+len(w6),r))
for r,t in D['roots']: walk(r,t,0,0,'')
res.sort()
import statistics
c=[x[0] for x in res]
print(len(c),sum(c),statistics.median(c),c[-10:])
print('roots of top', [x[2] for x in res[-10:]])
print('sum>1000',sum(x for x in c if x>1000), sum(1 for x in c if x>1000))
