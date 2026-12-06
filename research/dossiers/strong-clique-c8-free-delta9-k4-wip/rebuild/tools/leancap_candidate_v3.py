#!/usr/bin/env python3
"""CANDIDATE v3 = v2 + STRC6/RLCHK6.md minor fixes N2,N3,N4 (v2 OK-WITH-NOTES). v1/v2 kept byte-identical.
v2: fixes STRC6/RLCHK5.md B1,B3,M3,M4,M5,m1,m4,m5.
leancap NEED_ANON_MB LOG MODE -- lean ARGS...   MODE = relaxed | parity (from the gate's MODE= line).
Containment for ONE Lean compile: the command must be lean itself (basename 'lean'; no shell wrappers, so PDEATHSIG holds).
Job: own process group, nice 19, oom_score_adj 1000, RLIMIT_AS 12e9 (lean needs >1.2 GiB VA), PR_SET_PDEATHSIG(SIGKILL) checked;
this watcher is a child subreaper named 'leancap' with PDEATHSIG(SIGTERM). Every 0.05 s: sum RssAnon+RssShmem over all live
descendants (zombies count 0; status read only for descendants) and kill at > NEED+150 MB (rc 137, LEAN_ANON_KILL);
MemAvailable < 1000 MB or unreadable -> kill (rc 75, LEAN_LOWAVAIL_KILL); a descendant with oom_score_adj < 1000 -> kill (rc 75).
W=29 tripwires (rc 75, LEAN_W29_YIELD): all modes - W=29 log ends rc=75 and < 150 s old (checked every 1 s);
relaxed mode - ANY l8split_cert.py l 8 21 29 driver not in T/t/Z/X (dynamic discovery, rescan every 1 s, known pids every tick),
or a fresh /tmp/slotmgr_pending.json. On TERM/INT/HUP: kill all (rc 128+sig). Leftover descendants after the job exits are killed.
Any unexpected exception kills the tree (finally). Exit code = job's exit code otherwise."""
import os, sys, time, signal, ctypes, resource, json, subprocess
def usage(): print('usage: leancap NEED(100..1000) LOG relaxed|parity -- lean ARGS...', file=sys.stderr); sys.exit(2)
if len(sys.argv)<6 or sys.argv[4]!='--' or not sys.argv[1].isdigit(): usage()
need=int(sys.argv[1]); LOG=sys.argv[2]; MODE=sys.argv[3]; cmd=sys.argv[5:]
if not (100<=need<=1000) or MODE not in ('relaxed','parity') or os.path.basename(cmd[0])!='lean': usage()
W29LOG='/workspace/research/TIERCcheck/certs_l8_sr21_le29_clean.log'; PENDING='/tmp/slotmgr_pending.json'
ME=os.getpid(); TAG=' '.join(cmd)[:300]
def log(msg):
    line=time.strftime('%Y-%m-%d %H:%M:%S %Z ')+msg+': '+TAG+'\n'
    for p in (LOG, '/tmp/leancap_fallback.log'):
        try:
            with open(p,'a') as f: f.write(line); return
        except OSError: pass
def rd(path, mode='r'):
    with open(path, mode) as f: return f.read()
def stat_of(pid):
    st=rd(f'/proc/{pid}/stat'); f=st[st.rindex(')')+2:].split(); return f[0], int(f[1])   # state, ppid
def memavail():
    try:
        for l in rd('/proc/meminfo').splitlines():
            if l.startswith('MemAvailable:'): return int(l.split()[1])//1024
    except Exception: pass
    return 0
def is_w29(cmd):
    for i,t in enumerate(cmd):
        if t.endswith('l8split_cert.py') and cmd[i+1:i+5]==['l','8','21','29']: return True
    return False
def w29_pids():
    out=set()
    for d in os.listdir('/proc'):
        if not d.isdigit(): continue
        try:
            c=[x.decode(errors='replace') for x in rd(f'/proc/{d}/cmdline','rb').split(b'\0') if x]
            if is_w29(c): out.add(int(d))
        except (FileNotFoundError, ProcessLookupError): pass
        except Exception: out.add(int(d))      # unreadable: treat as a possible driver (fail closed)
    return out
def w29_running(pids):
    for p in pids:
        try:
            if stat_of(p)[0] not in ('T','t','Z','X'): return p
        except (FileNotFoundError, ProcessLookupError): pass
        except Exception: return p
    return None
def w29_log_waiting():
    try:
        if time.time()-os.stat(W29LOG).st_mtime >= 150: return False
        with open(W29LOG,'rb') as f:
            f.seek(0,2); n=f.tell(); f.seek(max(0,n-600)); tail=f.read().decode(errors='replace').rstrip('\n').split('\n')[-1]
        return 'rc=75' in tail
    except FileNotFoundError: return False
    except Exception: return True
def pending_fresh():
    try:
        with open(PENDING) as f: w=json.load(f)
        return time.time()-float(w.get('t',0)) < 180
    except FileNotFoundError: return False
    except Exception: return True
libc=ctypes.CDLL(None, use_errno=True)
ORIG_PPID=os.getppid()
libc.prctl(15, ctypes.c_char_p(b'leancap'), 0, 0, 0)          # PR_SET_NAME
libc.prctl(1, signal.SIGTERM, 0, 0, 0)                        # PR_SET_PDEATHSIG: cancel the tree if the wrapper dies
if libc.prctl(36, 1, 0, 0, 0)!=0: log('LEAN_SUBREAPER_FAIL'); sys.exit(70)
child=None; main_rc=None
def snapshot():
    par={}
    for d in os.listdir('/proc'):
        if not d.isdigit(): continue
        try: par[int(d)]=stat_of(d)[1]
        except Exception: pass
    desc=set(); changed=True
    while changed:
        changed=False
        for p,pp in par.items():
            if p not in desc and (pp==ME or pp in desc): desc.add(p); changed=True
    kb=0; lowadj=[]
    for p in desc:
        try:
            st=rd(f'/proc/{p}/status'); state='?'; a=s=0
            for l in st.splitlines():
                if l.startswith('State:'): state=l.split()[1]
                elif l.startswith('RssAnon:'): a=int(l.split()[1])
                elif l.startswith('RssShmem:'): s=int(l.split()[1])
            if state in ('Z','X'): continue
            kb+=a+s
            if int(rd(f'/proc/{p}/oom_score_adj').strip())<1000: lowadj.append(p)
        except (FileNotFoundError, ProcessLookupError): pass
        except Exception: lowadj.append(p)     # unreadable descendant: fail closed
    return desc, kb, lowadj
def reap():
    global main_rc
    while True:
        try: p,st=os.waitpid(-1, os.WNOHANG)
        except ChildProcessError: return
        if p==0: return
        if p==child: main_rc=os.waitstatus_to_exitcode(st)
def killall():
    if child is not None and main_rc is None:
        for sig in (signal.SIGSTOP, signal.SIGKILL):
            try: os.killpg(child, sig)
            except Exception: pass
    for _ in range(40):
        d,_,_=snapshot()
        if not d: return
        for p in d:
            try: os.kill(p, signal.SIGSTOP)
            except Exception: pass
        d,_,_=snapshot()
        for p in d:
            try: os.kill(p, signal.SIGKILL)
            except Exception: pass
        reap(); time.sleep(0.05)
def preexec():
    os.setpgid(0,0); os.nice(19)
    if libc.prctl(1, signal.SIGKILL, 0, 0, 0)!=0: os._exit(70)
    if os.getppid()!=ME: os._exit(137)
    with open('/proc/self/oom_score_adj','w') as f: f.write('1000')
    lim=12*10**9; resource.setrlimit(resource.RLIMIT_AS,(lim,lim))
env=dict(os.environ, OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', MKL_NUM_THREADS='1', MIMALLOC_PURGE_DELAY='0', MIMALLOC_ARENA_RESERVE='65536')
stopping={'sig': signal.SIGTERM if os.getppid()!=ORIG_PPID else None}
def onsig(s,_): stopping['sig']=s
for s in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP): signal.signal(s, onsig)
if stopping['sig']: log('LEAN_CANCELLED_BEFORE_START'); sys.exit(128+int(stopping['sig']))
known=w29_pids()
if w29_log_waiting() or (MODE=='relaxed' and (w29_running(known) or pending_fresh())): log('LEAN_W29_YIELD before start'); sys.exit(75)
try: pr=subprocess.Popen(cmd, preexec_fn=preexec, env=env)
except FileNotFoundError: log('LEAN_NOTFOUND'); sys.exit(127)
except PermissionError: log('LEAN_NOPERM'); sys.exit(126)
except subprocess.SubprocessError as e: log(f'LEAN_PREEXEC_FAIL {e!r}'); sys.exit(70)
child=pr.pid; rc=None; tick=0; peak=0
log(f'LEAN_START pid={child} need={need} cap={need+150}MB mode={MODE}')
try:
    while True:
        if stopping['sig']: killall(); log(f'LEAN_CANCELLED sig={stopping["sig"]}'); rc=128+int(stopping['sig']); break
        d,kb,lowadj=snapshot(); peak=max(peak,kb)
        if kb//1024>need+150: killall(); log(f'LEAN_ANON_KILL anon+shmem={kb//1024}MB > need+150={need+150}MB'); rc=137; break
        if lowadj: killall(); log(f'LEAN_OOMADJ_KILL pids={lowadj[:5]}'); rc=137; break
        ma=memavail()
        if ma<1000: killall(); log(f'LEAN_LOWAVAIL_KILL MemAvailable={ma}MB'); rc=75; break
        if tick%20==0:
            if w29_log_waiting(): killall(); log('LEAN_W29_YIELD W=29 log rc=75'); rc=75; break
            if MODE=='relaxed':
                known=w29_pids()
                if pending_fresh(): killall(); log('LEAN_W29_YIELD slotmgr pending'); rc=75; break
        if MODE=='relaxed':
            p=w29_running(known)
            if p: killall(); log(f'LEAN_W29_YIELD driver {p} running'); rc=75; break
        reap()
        if main_rc is not None:
            d,_,_=snapshot()
            if d: killall(); log(f'LEAN_STRAY_KILL {len(d)} leftover descendant(s)')
            rc=main_rc; break
        tick+=1; time.sleep(0.05)
except Exception as e:
    log(f'LEAN_EXCEPTION {e!r}')
finally:
    if rc is None:
        try: killall(); log('LEAN_EXCEPTION_KILL')
        except Exception: pass
        rc=70
reap(); pr.returncode=main_rc if main_rc is not None else rc; log(f'LEAN_END rc={rc} peak_anon_shmem={peak//1024}MB')
sys.exit(rc if rc>=0 else 128-rc)
