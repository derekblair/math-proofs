from vi5_two_anchor_conditional import *

def stats(cats,ordered):
 V,C=assemble(cats,ordered);n=len(V);P=[sum(1<<a for a,b in C if b==j) for j in V]
 out=[{} for _ in range(2)];pairs=[(a,b) for a,b in combinations(V,2) if (a,b) not in C and (b,a) not in C]
 pos=[0]*n;free=[sum(1<<a for a in V if not P[a] & ~mask) & ~mask for mask in range(1<<n)]
 def go(I,r):
  if r==n:
   p,q=pos[0],pos[1];u,v=sorted((p,q))
   key=(u,v-u-1);t=out[int(p>q)]
   if key not in t:t[key]=[0]+[0]*len(pairs)
   row=t[key];row[0]+=1
   for i,(a,b) in enumerate(pairs,1):row[i]+=pos[a]<pos[b]
   return
  bitset=free[I]
  while bitset:
   b=bitset&-bitset;bitset^=b;pos[b.bit_length()-1]=r
   go(I|b,r+1)
 go(0,0)
 return pairs,out

def emit(cats,ordered):
 pairs,out=stats(cats,ordered)
 print(len(pairs),*[x for p in pairs for x in p])
 for m in out:
  print(len(m),*[x for k,v in sorted(m.items()) for x in (*k,*v)])
if __name__=="__main__":
 for o in (False,True):
  C,adj=get_graph(o)
  import contextlib
  with open('vi5_two_anchor_data'+str(int(o))+'.txt','w') as f, contextlib.redirect_stdout(f):
   print(len(C))
   for i,(s,H) in enumerate(C):
    print(s)
    emit([C[i]],o)
   print(sum(a.bit_count() for a in adj))
   for i,row in enumerate(adj):
    for j in range(i+1,len(C)):
     if row>>j&1:
      print(i,j)
      emit([C[i],C[j]],o)
