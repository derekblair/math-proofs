import sys,os,re,subprocess
from pathlib import Path
M=Path(os.environ['MATHLIB_ROOT']).resolve(); base=M/'.lake/build/lib/lean'
L=os.environ.get('LEAN','lean')
here=Path.cwd();O=here/'overlay';O.mkdir(exist_ok=True)
deps=list((M/'.lake/packages').glob('*/.lake/build/lib/lean'))
paths=[O,base,*deps]
env=os.environ|{'LEAN_PATH':':'.join(map(str,paths))}
seen=set()
def visit(a):
 if not a.startswith('Mathlib.'):return
 p=Path(a.replace('.','/'))
 if any((d/p.with_suffix('.olean')).exists() for d in paths):return
 if a in seen:return
 seen.add(a)
 src=M/p.with_suffix('.lean')
 imp=re.findall(r'^(?:(?:public|private|meta)\s+)*import\s+([\w.]+)',src.read_text(),re.MULTILINE)
 for w in imp:visit(w)
 dest=O/p.with_suffix('.olean')
 dest.parent.mkdir(parents=True,exist_ok=True)
 print('building',a,flush=True)
 subprocess.run([str(L),'--root='+str(M),'-o',str(dest),str(src)],env=env,check=True)
for a in sys.argv[1:]:visit(a)
print('built',len(seen))
