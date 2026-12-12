#!/usr/bin/env python3
import os,subprocess,sys,time
label=sys.argv[1]
start=time.monotonic()
p=subprocess.Popen(sys.argv[2:])
_,status,usage=os.wait4(p.pid,0)
p.returncode=os.waitstatus_to_exitcode(status)
print(f'{label} elapsed_s={time.monotonic()-start:.6f} maxRSS_kB={usage.ru_maxrss}',file=sys.stderr)
sys.exit(p.returncode)
