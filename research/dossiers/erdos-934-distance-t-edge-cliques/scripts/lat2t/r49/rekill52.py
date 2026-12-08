# Round 52: re-establish the legacy r38_mub.pkl values (no kill record) as fresh, fingerprinted, recorded kills.
# For each (i, -s) in r38_mub.pkl: run neg49.kills at exactly s (NEPS=old, same fingerprint); record only observed kills.
# Output in neg49 format {i: (-s, 'rekill52')} + __fp__/__fpdata__, usable via lp41 MUBNEG.
import sys,os,pickle
os.environ['NEPS']='old'
import neg49
from fp49 import fingerprint
R=pickle.load(open('/var/tmp/e934/r38_mub.pkl','rb')); FP,FD=fingerprint('old'); out={}
for i,ms in sorted(R.items()):
    s=-int(ms); j=neg49.POS.get(id(neg49.P[i]))
    if j is None: print(i,'not a stage-1 survivor; skipped',flush=True); continue
    ok=neg49.kills(j,s); print(i,'s=%d'%s,'killed' if ok else 'NOT killed',flush=True)
    if ok: out[i]=(-s,'rekill52')
out['__fp__']=FP; out['__fpdata__']=FD; out['__src__']=('r38_mub.pkl',__import__('hashlib').sha256(open('/var/tmp/e934/r38_mub.pkl','rb').read()).hexdigest())
pickle.dump(out,open('/var/tmp/e934/r52_r38rekill.fp.pkl','wb')); print('wrote',len(out)-3,'recorded kills')
