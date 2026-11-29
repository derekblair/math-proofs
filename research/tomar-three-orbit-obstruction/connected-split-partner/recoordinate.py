"""Normalize a selected retained literal auxiliary with split omitted graph into three fibres."""
import json,sys
def reroot(path,k):
 w=json.load(open(path))
 target={tuple(t)for C in w['orthogonal'][k]for t in C}
 left=[tuple(t)for C in w['parallel']for t in C if tuple(t) not in target]
 B=[set()for i in range(27)]
 for u in left:
  for p in u:B[p].update(u)
 U=set(range(27)); C=[]
 while U:
  S=set();R=[min(U)]
  for p in R:
   if p in S:continue
   S.add(p);R.extend(sorted(B[p]-S))
  U-=S;C.append(sorted(S))
 assert [len(s)for s in C]==[9]*3
 p={x:i for i,x in enumerate(sum(C,[]))}
 tr=lambda J:[sorted(p[x]for x in t)for t in J]
 l=[k]+[i for i in range(len(w['orthogonal']))if i!=k]
 return dict(parallel=[tr(C)for C in w['parallel']],labels=w['labels'],lines=[w['lines'][i]for i in l],
             orthogonal=[[tr(C)for C in w['orthogonal'][i]]for i in l])
if __name__=='__main__':
 print(json.dumps(reroot(sys.argv[1],int(sys.argv[2])),separators=(',',':')))
