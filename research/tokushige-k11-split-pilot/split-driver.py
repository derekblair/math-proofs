from pathlib import Path
from subprocess import run
import sys
idx=int(sys.argv[1])
source=sys.argv[2]
failed=[]
for path in sorted(Path().glob('AUGMENTED-?.log')):
    for line in path.read_text().splitlines():
        f=line.split()
        if f[0].isdigit() and f[2]=='0':
            failed.append((f[:2],line.split(' p ')[1].split()))
for j,(key,p) in enumerate(failed):
    if j%3!=idx:continue
    q=run([source,'TAIL-ROSTER.tsv',*p],check=True,capture_output=True,text=True)
    print(*key,q.stdout.strip())
