# Round 43: per-root IP test of chosen roster profiles with/without the R9/R10 rows (env R43=1). Exploratory (no certs).
import pickle,json,sys,os
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','r37'))
import prove37
from vmodel37 import anchor_reps
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb'))
def prof(i):
    q=P[i]; p={k:q[k] for k in ('cp2','cp3','e','lam2','n111','n222','n333')}
    p['types']=[[list(t),c] for t,c in q['types']]; p['E']=[[list(a),b] for a,b in q['E'].items()]; return p
if __name__=="__main__":
    for i in [int(a) for a in sys.argv[1].split(',')]:
        p=prof(i); reps,_=anchor_reps(p['cp2'])
        out=[]
        for rep in reps:
            tr,inf=prove37.prove(p,rep,int(sys.argv[2]) if len(sys.argv)>2 else 2000); out.append((rep,inf))
        print(i,(p['cp2'],p['cp3'],p['e']),out,flush=True)
