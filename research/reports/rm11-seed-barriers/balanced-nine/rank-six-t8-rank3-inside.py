from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, check_output
P=Path(__file__).resolve().parent
S=(P/'rank-six-t6-rC4-inner.cpp').read_text()
i=S.index(' for(int w:{24,26,28})')
with TemporaryDirectory() as td:
    cpp=Path(td)/'atlas.cpp'
    cpp.write_text(S[:i]+(P/'rank-six-t8-rank3-inside.inc').read_text()+'\n}\n')
    exe=cpp.with_suffix('')
    run(['c++','-O3','-std=c++20',str(cpp),'-o',str(exe)],check=True)
    print(check_output([str(exe),'4'],text=True))
