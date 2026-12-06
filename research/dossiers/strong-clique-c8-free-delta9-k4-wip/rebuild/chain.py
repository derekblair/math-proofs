#!/usr/bin/env python3
"""Clean rebuild chain (Dee 2026-12-05 20:25): rebuild rebuild/order.txt (stale modules + all downstream within the import
closure of K4D9F.AxFinal, topological order) one Lean at a time via c.sh (memory gate, 1000 MiB cap), no RESUME.
Checkpoint: rebuild/done.txt (restart skips done modules). Oleans of every module backed up first to
/workspace/research/STRC6/k4d9_olean_bak_20261205. Over-cap (rc=99): K4D9W52.B10 -> restore backup olean, log, continue;
any other module -> restore backup, STOP. Lock timeout (rc=75) -> wait and retry."""
import os, re, subprocess, shutil, time, sys
H='/workspace/research/STRC6/k4d9/rebuild'; OD='/workspace/research/STRC6/k4d9_olean'; BK='/workspace/research/STRC6/k4d9_olean_bak_20261205'
SRC='/workspace/research/STRC6/k4d9/lean_probe/src'; EXT=['.olean','.olean.private','.olean.server','.ilean','.ir','.ir.sig']
order=open(H+'/order.txt').read().split()
log=open(H+'/chain.log','a')
def L(s): log.write(time.strftime('%F %T ')+s+'\n'); log.flush()
def files(base,m): return [os.path.join(base,m.replace('.','/')+e) for e in EXT]
if not os.path.exists(BK+'/.complete'):
    for m in order:
        for src,dst in zip(files(OD,m),files(BK,m)):
            if os.path.exists(src): os.makedirs(os.path.dirname(dst),exist_ok=True); shutil.copy2(src,dst)
    open(BK+'/.complete','w').write('backup of %d modules\n'%len(order)); L('backup done %d modules -> %s'%(len(order),BK))
def restore(m):
    for src,dst in zip(files(BK,m),files(OD,m)):
        if os.path.exists(src): shutil.copy2(src,dst)
done=set(open(H+'/done.txt').read().split()) if os.path.exists(H+'/done.txt') else set()
env=dict(os.environ, NEED='1000', SETUP='1', SRC=SRC, ODIR=OD); env.pop('RESUME',None)
L('start: %d to go of %d'%(len([m for m in order if m not in done]),len(order)))
for i,m in enumerate(order):
    if m in done: continue
    for att in range(20):
        t0=time.time()
        out=subprocess.run(['/workspace/research/STRC6/k4d10/lean/c.sh',m],env=env,capture_output=True,text=True).stdout
        rc=None; hw=''
        for ln in out.splitlines():
            r=re.match(r'rc=(\d+) ',ln)
            if r: rc=int(r.group(1))
            if ln.startswith('VmHWM'): hw=ln.split('=')[1]
        if rc!=75: break
        L('rc=75 (lock/gate timeout) %s, retry %d'%(m,att)); time.sleep(60)
    if m=='K4D9F.AxFinal': open(H+'/AxFinal.out','w').write(out)
    if rc==0:
        with open(H+'/done.txt','a') as f: f.write(m+'\n')
        L('%d/%d rc=0 %s hw=%s %ds'%(i+1,len(order),m,hw,time.time()-t0)); continue
    if rc==99 and m=='K4D9W52.B10':
        restore(m); L('%d/%d rc=99 %s hw=%s -> OVER CAP: restored backup olean (kept existing), continuing; split = follow-up'%(i+1,len(order),m,hw))
        with open(H+'/done.txt','a') as f: f.write(m+'\n')
        continue
    if rc==99: restore(m)
    open(H+'/fail_%s.out'%m,'w').write(out)
    L('%d/%d rc=%s %s hw=%s -> STOP (backup restored if over cap; output in fail_%s.out)'%(i+1,len(order),rc,m,hw,m)); print('STOP'); sys.exit(1)
L('REBUILD DONE'); print('REBUILD DONE')
