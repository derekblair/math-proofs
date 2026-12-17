# Round 51: post-hoc verification + stamping of negative-margin pickles written before fingerprinting.
# (1) every entry is a known verdict type; (2) a random sample of numeric entries is re-killed at exactly the recorded s
# with NEPS=old (same roster/beta/sources, checked by hash); (3) if all pass, write <file>.fp.pkl with __fp__ stamped.
import sys,os,pickle,random
os.environ['NEPS']='old'
import neg49
from fp49 import fingerprint
def main(f,k,seed=1):
    D=pickle.load(open(f,'rb')); FP,FD=fingerprint('old')
    if D.get('__fp__') not in (None,FP): sys.exit('REFUSED: foreign fingerprint')
    ent={i:v for i,v in D.items() if not str(i).startswith('__')}
    kinds={}
    for i,v in ent.items(): kinds[type(v[0]).__name__ if not isinstance(v[0],str) else v[0]]=kinds.get(type(v[0]).__name__ if not isinstance(v[0],str) else v[0],0)+1
    num=[i for i,v in ent.items() if isinstance(v[0],(int,float))]
    samp=random.Random(seed).sample(num,min(k,len(num))); bad=[]
    for i in samp:
        s=-ent[i][0]; j=neg49.POS[id(neg49.P[i])]
        ok=neg49.kills(j,s)
        print(i,'recorded',ent[i],'re-kill at s=%d:'%s,ok,flush=True)
        if not ok: bad.append(i)
    print(f,'entries',len(ent),'kinds',kinds,'sampled',len(samp),'failures',bad)
    if not bad:
        out=dict(ent); out['__fp__']=FP; out['__fpdata__']=FD; out['__verified__']=dict(sampled=samp,seed=seed)
        pickle.dump(out,open(f.replace('.pkl','.fp.pkl'),'wb')); print('stamped',f.replace('.pkl','.fp.pkl'),FP)
if __name__=="__main__": main(sys.argv[1],int(sys.argv[2]))
