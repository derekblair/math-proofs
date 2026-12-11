# Round 53: run vleaf53 over a certs.jsonl, resumable. Output: OUT (jsonl of verdicts, sha of the cert line included).
# Usage: vrun53.py CERTS.jsonl OUT.jsonl [NP]   (OMP_NUM_THREADS=1; each worker is one plain-python verifier)
import sys,os,json,hashlib,time
from multiprocessing import Pool
import vleaf53
def work(line):
    C=json.loads(line); h=hashlib.sha256(line.encode()).hexdigest()[:16]; t=time.time()
    try: r=vleaf53.verify(C)
    except Exception as e: r=dict(ok=False,why='EXC '+repr(e)[:200])
    return json.dumps(dict(profile_id=C['profile_id'],s=C['s'],kind=C['kind'],line_sha=h,ok=bool(r['ok']),why=r['why'],stat=r.get('stat'),secs=round(time.time()-t,1)))
if __name__=="__main__":
    cf,of=sys.argv[1],sys.argv[2]; np_=int(sys.argv[3]) if len(sys.argv)>3 else 4
    done=set()
    if os.path.exists(of):
        for l in open(of): d=json.loads(l); done.add((d['profile_id'],d['s'],d['kind']))
    todo=[]
    for l in open(cf):
        l=l.rstrip('\n'); d=json.loads(l)
        if (d['profile_id'],d['s'],d['kind']) not in done: todo.append((len(l),l))
    todo=[l for _,l in sorted(todo,key=lambda x:x[0])]
    print('todo',len(todo),'done',len(done),flush=True); t0=time.time(); n=0
    with Pool(np_,maxtasksperchild=100) as pool, open(of,'a') as out:
        for r in pool.imap_unordered(work,todo,chunksize=1):
            out.write(r+'\n'); out.flush(); n+=1
            if n%100==0 or not json.loads(r)['ok']: print(n,'/',len(todo),'%.0fs'%(time.time()-t0),'' if json.loads(r)['ok'] else r,flush=True)
    print('FINISHED',n,flush=True)
