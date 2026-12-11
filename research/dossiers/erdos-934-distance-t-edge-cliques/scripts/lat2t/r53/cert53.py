# Round 53: build stage2 kill certificates. Usage: cert53.py OUT.json.gz i:s:kind [i:s:kind ...]
# (kind s2e|s2f; ell = lhs(p) + s with lhs from run_beta(4,40,240,15), NEPS = original R10 Neps, as in neg49 NEPS=old.)
import sys,os,json,gzip,time,hashlib
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(HERE,'..','r49'))
os.environ['NEPS']='old'
import neg49
from rec53 import record
def prof_json(p):
    return dict(cp2=p['cp2'],cp3=p['cp3'],e=p['e'],lam2=p['lam2'],n111=p['n111'],n222=p['n222'],n333=p.get('n333',0),
                types=[[list(t),n] for t,n in p['types']],E=[[list(k),v] for k,v in p['E'].items()])
def one(i,s,kind):
    j=neg49.POS[id(neg49.P[i])]; p,x,lhs=neg49.S[j]; t=time.time()
    C=record(p,x,lhs+s,kind); assert C is not None and C['verdict'] in ('killed','killed-s1')
    C.update(profile_id=i,s=s,profile=prof_json(p),secs=round(time.time()-t,1)); return C
if __name__=="__main__":
    out=sys.argv[1]; certs=[]
    for a in sys.argv[2:]:
        i,s,k=a.split(':'); C=one(int(i),int(s),k); certs.append(C); print(i,s,k,C.get('stats'),C['secs'],flush=True)
    with gzip.open(out,'wt') as f: json.dump(dict(certs=certs),f,separators=(',',':'))
    print('wrote',out,os.path.getsize(out),'bytes sha256',hashlib.sha256(open(out,'rb').read()).hexdigest())
