from pathlib import Path
from subprocess import check_output
from sys import executable
p=Path(__file__).resolve().parent
for s in ('oracle','contact-oracle','hall-example','verify-cap-two'):
 got=check_output([executable,str(p/(s+'.py'))],cwd=p)
 assert got==(p/('CAP.log' if s=='verify-cap-two' else s+'.log')).read_bytes(),s
 print('PASS',s,flush=True)
