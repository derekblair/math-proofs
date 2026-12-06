#!/usr/bin/env python3
"""CANDIDATE v3 = v2 + STRC6/RLCHK6.md N5 (statvfs guarded, pending logged, ASCII need). v1/v2 kept byte-identical.
v2: fixes STRC6/RLCHK5.md B1,B2,M1,M2,m1-m3,m5.
memacct_lean NEED_ANON_MB [-q]: admission gate for ONE STRC6 Lean compile (STRC6/LEAN_LOWMEM.md s4).
memacct.py (W=29's gate) and memacct_v2.py are imported read-only (no .pyc written) and stay byte-identical.
One /proc snapshot for W=29/heavy detection (stat+cmdline only; memacct.py/memacct_v2.py then do their own accounting scan; vanished pids ignored; any other read error FAILS CLOSED as W29_ACTIVE).
WAIT unconditionally (rc 75) if: W=29 log ends in rc=75 and is < 150 s old; /workspace free < 17 GiB; a v149_case/v149_c7case/
l8split l 7 driver runs; or any heavy job (lean/cadical*/cake_lpr.bin/drat-trim/xz/leancap) runs.
W29_ACTIVE (a l8split_cert.py l 8 21 29 driver not in T/t/Z/X, matched on argv tokens; or fresh /tmp/slotmgr_pending.json < 180 s)
 -> strict parity with run_low_d5.sh heavy path: admit iff memacct.py effective_free >= 4500. Prints MODE=W29_PARITY.
Otherwise (W=29 paused/absent) admit iff C2 MemAvailable - reserved_v2 >= need+300 and C3 MemAvailable >= max(2200, need+1500).
Prints MODE=RELAXED; the runner passes the mode to leancap, which then yields (rc 75) the moment any W=29 driver runs.
Exit 0 admit, 75 wait, 2 usage."""
import os, sys, time, importlib.util
sys.dont_write_bytecode = True
def load(name, path):
    s=importlib.util.spec_from_file_location(name, path); m=importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
V1=load('memacct_v1','/workspace/research/sched/memacct.py'); V2=load('memacct_v2','/workspace/research/sched/memacct_v2.py')
MARGIN=300; FLOOR=2200
HEAVY=('lean','cadical','cadical195','cake_lpr.bin','drat-trim','xz','leancap')
W29LOG='/workspace/research/TIERCcheck/certs_l8_sr21_le29_clean.log'; PENDING='/tmp/slotmgr_pending.json'
def is_w29(cmd):
    for i,t in enumerate(cmd):
        if t.endswith('l8split_cert.py') and cmd[i+1:i+5]==['l','8','21','29']: return True
    return False
def is_other_driver(cmd):
    for i,t in enumerate(cmd):
        if t.endswith('v149_case.py') or t.endswith('v149_c7case.py'): return True
        if t.endswith('l8split_cert.py') and cmd[i+1:i+3]==['l','7']: return True
    return False
def is_lean(comm, cmd): return comm=='lean' or bool(cmd and (cmd[0]=='lean' or cmd[0].endswith('/bin/lean')))
def snapshot():
    """-> (w29_running, other_driver, heavy_count, read_error)"""
    w29=other=False; heavy=0; err=False
    for d in os.listdir('/proc'):
        if not d.isdigit(): continue
        try:
            with open(f'/proc/{d}/stat') as f: st=f.read()
            comm=st[st.index('(')+1:st.rindex(')')]; state=st[st.rindex(')')+2:].split()[0]
            with open(f'/proc/{d}/cmdline','rb') as f: cmd=[c.decode(errors='replace') for c in f.read().split(b'\0') if c]
        except (FileNotFoundError, ProcessLookupError): continue
        except Exception: err=True; continue
        if state in ('T','t','Z','X'): continue
        if is_w29(cmd): w29=True
        if is_other_driver(cmd): other=True
        if comm in HEAVY or is_lean(comm, cmd): heavy+=1
    return w29, other, heavy, err
def w29_log_waiting():
    try:
        if time.time()-os.stat(W29LOG).st_mtime >= 150: return False
        with open(W29LOG,'rb') as f:
            f.seek(0,2); n=f.tell(); f.seek(max(0,n-600)); tail=f.read().decode(errors='replace').rstrip('\n').split('\n')[-1]
        return 'rc=75' in tail
    except FileNotFoundError: return False
    except Exception: return True          # fail closed
def pending_fresh():
    try:
        import json
        with open(PENDING) as f: w=json.load(f)
        return time.time()-float(w.get('t',0)) < 180
    except FileNotFoundError: return False
    except Exception: return True          # fail closed
def main():
    a=[x for x in sys.argv[1:] if x!='-q']; quiet='-q' in sys.argv
    if len(a)!=1 or not (a[0].isascii() and a[0].isdigit()) or not (100<=int(a[0])<=1000):
        print('usage: memacct_lean_candidate_v2.py NEED_ANON_MB(100..1000) [-q]', file=sys.stderr); sys.exit(2)
    need=int(a[0])
    if w29_log_waiting(): print('WAIT: W=29 log ends rc=75 (<150 s)'); sys.exit(75)
    try: s=os.statvfs('/workspace'); low=s.f_bavail*s.f_frsize < 17*2**30
    except OSError: low=True
    if low: print('WAIT: /workspace free < 17 GiB'); sys.exit(75)
    w29,other,heavy,err=snapshot()
    if other: print('WAIT: v149/C7 driver running'); sys.exit(75)
    if heavy: print(f'WAIT: heavy={heavy} job(s) running (serialization)'); sys.exit(75)
    pend=pending_fresh()
    if w29 or err or pend:
        av,tot,eff,_=V1.account(); ok=eff>=4500
        print(f'MODE=W29_PARITY (w29={w29} readerr={err} pending={pend}) memacct.py effective_free={eff} MB (need 4500) -> {"ADMIT" if ok else "WAIT"}')
        sys.exit(0 if ok else 75)
    av,tot,eff,rows=V2.account()     # no lean is running (heavy==0), so no Lean-specific headroom adjustment is needed
    c2=eff>=need+MARGIN; c3=av>=max(FLOOR, need+1500); ok=c2 and c3
    if not quiet: print(f'MemAvailable={av} MB reserved_v2={tot} MB eff={eff} MB need_anon={need}')
    print(f'MODE=RELAXED C2 eff>={need+MARGIN}: {c2} ({eff})  C3 MemAvailable>={max(FLOOR,need+1500)}: {c3} ({av}) -> {"ADMIT" if ok else "WAIT"}')
    sys.exit(0 if ok else 75)
if __name__=='__main__': main()
