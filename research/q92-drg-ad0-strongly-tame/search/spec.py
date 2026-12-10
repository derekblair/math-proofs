# Spectral Hall certificate for a_d>0 classes with varying block degrees.
import sys, ast, numpy as np
sys.path.insert(0,'/workspace/research/WIDE/q92')
from fasttame import spheres, bits, sph
from prof import load
D_='/var/tmp/wide/q92/drg/'
recs=[ast.literal_eval(l) for l in open('prof_all.log') if l.startswith('{')]
var={}
for r in recs:
    if r['g']=='flag-pg25.am': continue
    if not(len(r['corr'])<=1 and len(r['Bm1'])<=1 and len(r['B0'])<=1 and len(r['B0r'])<=1):
        var.setdefault(r['g'],{})[r['D']]=r
for g,cl in sorted(var.items(), key=lambda t: list(t[1].values())[0]['n']):
    path=D_+('g/' if g.endswith('.g') else 'am/')+g
    adj,n=load(path)
    if n>2500: continue
    Dist=np.zeros((n,n),dtype=np.int8)
    for v in range(n):
        for j,m in enumerate(spheres(adj,v,n)):
            for w in bits(m): Dist[v,w]=j
    th={}
    for j in range(1,int(Dist.max())+1):
        A=(Dist==j).astype(np.float64); kj=A[0].sum(); ev=np.sort(np.abs(np.linalg.eigvalsh(A)))
        # drop one copy of kj
        evl=list(np.linalg.eigvalsh(A)); evl.remove(max(evl)); th[j]=(kj,max(abs(e) for e in evl))
    for D,r in sorted(cl.items()):
        for nm,i,dd in (('Bm1',-1,r['Bm1']),('B0',0,r['B0'])):
            pos={k:v for k,v in dd.items() if k>0}
            if not pos or len(dd)<=1 and len(pos)==1 and nm=='Bm1' and D==1: continue
            j=D+i; kj,t=th[j]; dl=min(pos); bound=t*n/kj
            print(g,n,'D=%d'%D,nm,'j=%d'%j,"n'=%d"%sum(pos.values()),'delta=%d'%dl,'theta=%.3f'%t,'theta*v/k=%.2f'%bound,'CERT' if dl+1>bound+1e-9 else 'no',flush=True)
