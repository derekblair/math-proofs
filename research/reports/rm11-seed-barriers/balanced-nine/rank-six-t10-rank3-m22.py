from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
P=Path(__file__).resolve().parent
with TemporaryDirectory() as td:
    host=(P/'rank-six-t6-rC4-inner.cpp').read_text()
    i=host.index(' for(int w:{24,26,28})')
    tmp=Path(td)/'c4.cpp'
    tmp.write_text(host[:i]+(P/'rank-six-t10-r3-C4-Hclean.inc').read_text()+'\n}\n')
    for f,args in [(P/'rank-six-t10-r3-plane-m22.cpp',[]),(P/'rank-six-t10-r3-C2-H.cpp',[]),(tmp,['4'])]:
        exe=str(Path(td)/'check')
        run(['c++','-O3','-std=c++20',str(f),'-o',exe],check=True)
        run([exe,*args],check=True)
