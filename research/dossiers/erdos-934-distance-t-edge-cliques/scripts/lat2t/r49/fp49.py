# Round 51: fingerprint for negative-margin outputs (board _103 hazard). Everything that can change a kill verdict:
# the roster pickle, the stage-1/stage-2 source files, the N_eps choice, (kp,a2,a3,beta), and the projected-N_eps sources if NEPS=new.
# Grid/TL/cap are recorded but not part of the validity hash (they only weaken bounds).
import hashlib, os, json
H=os.path.dirname(os.path.abspath(__file__))
SRC=['../r21/g6_stage1.py','../r21/g6_stage2.py','../r22/stage1_beta.py','../r22/exactdeg.py','../r23/g6_stage2f.py','../r23/balance23.py']
SEMANTICS='neg49-v1: refine38 shift, kill at lhs+s => Mub=-s, only observed-kill grid endpoints, timeout=not killed'
SRC_NEW=['../r48/hmub48.py','../r47/hmub47p0.py']
ROSTER='/var/tmp/e934/r21_prof4.pkl'
def sha(path):
    h=hashlib.sha256()
    with open(path,'rb') as f:
        for b in iter(lambda: f.read(1<<20), b''): h.update(b)
    return h.hexdigest()
def fingerprint(neps,beta=15,kp=4,a2=40,a3=240,src_override=None):
    files=SRC+(SRC_NEW if neps=='new' else [])
    d=dict(semantics=SEMANTICS,roster=sha(ROSTER),neps=neps,beta=beta,kp=kp,a2=a2,a3=a3,
           src={f:sha(os.path.join(H,f)) for f in files if not (src_override and f in src_override)})
    if src_override: d['src'].update(src_override)
    return hashlib.sha256(json.dumps(d,sort_keys=True).encode()).hexdigest()[:24], d
