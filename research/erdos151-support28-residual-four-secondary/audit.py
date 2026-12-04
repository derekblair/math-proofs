from pathlib import Path
import json,re,sys
B={}
T={}
for l in Path(sys.argv[1]).read_text().splitlines():
 if l.startswith('JOB '):
  _,f,c,i,r=l.split();f=int(f);continue
 if l.startswith('isolated rep complete ') or l.startswith('exact seed completion 31 34444 1 '):
  m=re.search('([0-9]+) ({.*})$',l)
  i=int(m[1]);d=json.loads(m[2]);assert d['cap']==d['complete']==0
  o=B.setdefault((f,c),{});assert i not in o;o[i]=d
 if 'completion mode 1 ' in l:
  j=json.loads(l.split('completion mode 1 ',1)[1]);assert j['cap']==j['whole']==0
  T[(f,c)]=T.get((f,c),0)+j['nodes']
for f,c,K in [(30,'4444',429),(31,'34444',121)]:
 S=B[f,c];assert set(S)==set(range(K)),(f,c,len(S))
 n=sum(d['n'] for d in S.values());assert n==T[f,c]
 print(f,c,'mode1 exact all',K,'reps',n,'nodes, max',max(d['max'] for d in S.values()))
