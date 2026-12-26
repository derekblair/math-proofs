# Round 43: anchor-overlap split for cp2=2 profiles (board _29-_32). The anchor rep fixes h = |A1 cap A2|:
# ((0,1),(0,1)) -> h=2, ((0,1),(0,2)) -> h=1, ((0,1),(2,3)) -> h=0. For every cp2=2 profile still in the pair LP, run the
# per-root IP with R9/R10/R12 (R43=1) at each rep; an h is excluded only when the IP proves that rep infeasible (tree kept
# as a certificate, re-checked by verify_h43.py). Output /var/tmp/e934/r43_hfeas.pkl {roster id: sorted feasible h list}.
import os, sys, json, gzip, pickle
os.environ.setdefault('R43','2'); os.environ.setdefault('CUTS','0')
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H)
import t43, prove37
HOF={((0,1),(0,1)):2,((0,1),(0,2)):1,((0,1),(2,3)):0}
OUT='/var/tmp/e934/r43/hsplit'; os.makedirs(OUT,exist_ok=True)
F='/var/tmp/e934/r43_hfeas.pkl'; HF=pickle.load(open(F,'rb')) if os.path.exists(F) else {}
d=pickle.load(open('/var/tmp/e934/r41_lp_loop43.pkl','rb')); idx=d['idx']
TX=set(pickle.load(open('/var/tmp/e934/r43_typex.pkl','rb'))['kill'])
todo=[i for i in idx if t43.P[i]['cp2']==2 and i not in TX and i not in HF]
print('cp2=2 profiles to split',len(todo),flush=True)
for n,i in enumerate(todo):
    p=t43.prof(i); feas=[]; trees={}
    for rep,h in HOF.items():
        tr,inf=prove37.prove(p,rep,int(os.environ.get('CAP','1000')))
        if tr is None: feas.append(h)
        else: trees[json.dumps(list(map(list,rep)))]=tr
    if trees:
        with gzip.open(os.path.join(OUT,'h_%d.json.gz'%i),'wt') as fh: json.dump(dict(profile=p,trees=trees,r43=int(os.environ['R43'])),fh)
    HF[i]=sorted(feas)
    if n%10==0 or n==len(todo)-1: pickle.dump(HF,open(F+'.tmp','wb')); os.replace(F+'.tmp',F); print(n,i,HF[i],flush=True)
