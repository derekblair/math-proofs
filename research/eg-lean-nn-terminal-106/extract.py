from pathlib import Path
import hashlib,json,sys,itertools
GATE=((6,0),(9,1))
ROOT=Path(sys.argv[1])
OUT=Path(sys.argv[2])
source=(ROOT/'glue.py').read_text()
needle="        counts['extension','tested']+=1\n"
assert source.count(needle)==1
(OUT/'glue.py').write_text(source.replace(needle, needle+
"        if len(F)==5:\n         record(H,F,mm,sel, nf, ms, ids, G, M, new, marked, lens, path)\n"))
(OUT/'geom.py').write_bytes((ROOT/'geom.py').read_bytes())
sys.path.insert(0,str(OUT))
import geom,glue
rows=[]
def lift(G,M):
 marks={i for i in range(len(G)) if M>>i&1}
 def find():
  for first in range(len(G)):
   def dfs(L,used):
    last=L[-1]; d=len(L)
    if d>=3 and first in G[last] and L[1]<last:
     m=sum(v in marks for v in L)
     t=next((x for x in (8,16,32) if d+m<=x<=d+2*m),None)
     if t:return L,t
    if d<32:
     for v in sorted(G[last]):
      if v>first and v not in used:
       h=dfs(L+[v],used|{v})
       if h:return h
   h=dfs([first],{first})
   if h:return h
 L,t=find()
 d=len(L); m=sum(v in marks for v in L); k=t-d-m
 ports=[{w:(j if v in marks else 0) for j,w in enumerate(sorted(G[v]))} for v in range(len(G))]
 W=[]
 for i,v in enumerate(L):
  a,b=ports[v][L[i-1]],ports[v][L[(i+1)%d]]
  W.append([v,a])
  if v in marks:
   assert a!=b
   if k:W.append([v,3-a-b]);k-=1
   W.append([v,b])
 assert k==0 and len(W)==t and len(set(map(tuple,W)))==t
 return L,t,W,ports
def record(G,F,M,sel,nf,ms,ids,priorG,priorM,new,marked,lens,path):
 L,t,W,ports=lift(G,M)
 rows.append(dict(n=len(G),adj=[sorted(row) for row in G],marks=[i for i in range(len(G)) if M>>i&1],
  ports=[[list(p) for p in sorted(row.items())] for row in ports],cycle=L,target=t,lift=W,
  face_sets=[sorted(F[k]) for k in sorted(F)]+[sorted(ids)],attachment_edges=sel,face_size=nf,face_marks=ms,
  prior_n=len(priorG),prior_adj=[sorted(r) for r in priorG],prior_marks=[i for i in range(len(priorG)) if priorM>>i&1],
  created_vertices=new,new_marks=list(marked),gap_lengths=list(lens),directed_seams=path))
glue.record=record
s=(ROOT/'nn_adj_mix_last.py').read_text()
i=s.index('\nfor L,C,n in ')
exec(compile(s[:i],str(ROOT/'nn_adj_mix_last.py'),'exec'))
R=run((9,1),(6,0),(9,0),(9,1))
assert R[-1]==0 and R[1]['extension','survive']==1 and R[2]['extension','tested']==106
assert len(rows)==106 and not R[2]['extension','survive']
assert len({json.dumps((r['prior_adj'],r['prior_marks'],r['face_sets'][:-1]),sort_keys=True) for r in rows})==1
lines=[json.dumps(r,sort_keys=True,separators=(',',':')) for r in rows]
assert len(set(lines))==106
(OUT/'rows.jsonl').write_text('\n'.join(lines)+'\n')
print(R)
print('rows',len(rows),'SHA256',hashlib.sha256((OUT/'rows.jsonl').read_bytes()).hexdigest())
from collections import Counter
print('targets',Counter(r['target'] for r in rows),'n',Counter(r['n'] for r in rows),'face',Counter((r['face_size'],r['face_marks']) for r in rows))

