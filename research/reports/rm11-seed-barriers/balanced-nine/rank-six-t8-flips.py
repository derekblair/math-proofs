"""Verified replay: only the two-flip minimum (24 lows) is excluded."""
from pathlib import Path
from subprocess import run, check_output
from tempfile import TemporaryDirectory

root=Path(__file__).resolve().parent
with TemporaryDirectory() as td:
    E={}
    for name in ('tight-root','tight-four','tight-eight'):
        E[name]=str(Path(td)/name)
        run(['c++','-O3','-std=c++20',str(root/f'rank-six-t8-{name}.cpp'),'-o',E[name]],check=True)
    for r,stage,expected in [
        ('3','tight-eight','135 69 390 69795 0'),
        ('4','tight-four','2520 2520 52776 157752 412416 0 0'),
    ]:
        bank=check_output([E['tight-root'],'2',r],text=True)
        out=run([E[stage]],input=bank,text=True,capture_output=True,check=True).stdout.strip()
        assert out==expected,(r,stage,out,expected)
        print(r,stage,out,flush=True)
