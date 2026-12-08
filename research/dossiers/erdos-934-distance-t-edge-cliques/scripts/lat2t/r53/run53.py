# Round 53: FULL stage2 kill-certificate recording run, resumable and fingerprinted.
# Jobs: every kill the r52c LP certificate depends on (live MUBNEG columns at their s, live KILL0 at s = 0 with the kind of
# the file that recorded the kill, live MUBPOS at s = -t), deduplicated by (profile, s, kind).
# Output: OUTDIR/certs.jsonl (one certificate per line, each stamped with the run fingerprint) + OUTDIR/progress.log.
# Restart = rerun the same command: finished (i,s,kind) are skipped; a foreign fingerprint is refused.
import sys,os,json,gzip,hashlib,time
from multiprocessing import Pool
HERE=os.path.dirname(os.path.abspath(__file__)); ROOT=os.path.join(HERE,'..')
EXP=os.path.join(ROOT,'r49','r52c_lp.json.gz'); OUTD=os.environ.get('OUTDIR','/var/tmp/e934/r53_certs'); os.makedirs(OUTD,exist_ok=True)
SRC=[EXP,os.path.join(HERE,'rec53.py'),os.path.join(HERE,'cert53.py')]+[os.path.join(ROOT,d,f) for d,f in
     [('r21','g6_stage1.py'),('r21','g6_stage2.py'),('r22','exactdeg.py'),('r22','stage1_beta.py'),('r23','balance23.py'),
      ('r23','g6_stage2e.py'),('r23','g6_stage2f.py'),('r49','neg49.py')]]+['/var/tmp/e934/r21_prof4.pkl']
FP=hashlib.sha256(b''.join(hashlib.sha256(open(f,'rb').read()).digest() for f in SRC)+b'NEPS=old;beta=15;fmax=3;Cmax=2').hexdigest()[:24]
def jobs():
    X=json.load(gzip.open(EXP,'rt')); npi=X['meta']['n_pi']; J=set()
    for c in X['cols'][:npi]:
        j,ub,mu,pv,ex,kr,i,h=c
        if ub is not None: continue
        if pv=='MUBNEG': J.add((i,-int(mu),'s2f'))
        elif pv=='KILL0': J.add((i,0,'s2e' if kr[1].endswith('r23_s2e15.pkl') else 's2f'))
        elif pv=='MUBPOS': J.add((i,-int(mu),'s2f'))
    return sorted(J)
def work(a):
    import cert53
    i,s,k=a
    try: C=cert53.one(i,s,k); C['fp']=FP; return json.dumps(C,separators=(',',':'))
    except Exception as e: return json.dumps(dict(profile_id=i,s=s,kind=k,fp=FP,error=repr(e)))
if __name__=="__main__":
    J=jobs(); cf=os.path.join(OUTD,'certs.jsonl'); done=set()
    if os.path.exists(cf):
        for l in open(cf):
            d=json.loads(l)
            if d.get('fp')!=FP: sys.exit('REFUSED: certs.jsonl has a foreign fingerprint %s (run fp %s)'%(d.get('fp'),FP))
            if 'error' not in d: done.add((d['profile_id'],d['s'],d['kind']))
    todo=[a for a in J if a not in done]
    # s2e jobs last (slow); small ones first
    todo.sort(key=lambda a:(a[2]=='s2e',a))
    print('fp',FP,'jobs',len(J),'done',len(done),'todo',len(todo),flush=True)
    t0=time.time(); n=0
    with Pool(int(os.environ.get('NP','2')),maxtasksperchild=200) as pool, open(cf,'a') as out:
        for line in pool.imap_unordered(work,todo):
            out.write(line+'\n'); out.flush(); n+=1
            if n%25==0 or 'error' in line[:200]: print(n,'/',len(todo),'%.0fs'%(time.time()-t0),line[:160] if 'error' in line[:200] else '',flush=True)
    print('FINISHED',n,flush=True)
