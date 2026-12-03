"""Exact solver-free replays of the remaining deviation-eight roots."""
from pathlib import Path
from subprocess import run, check_output
from tempfile import TemporaryDirectory

root=Path(__file__).resolve().parent
with TemporaryDirectory() as td:
    E={}
    for name in ('tight-root','tight-four','tight-eight','extra-four','extra-eight'):
        E[name]=str(Path(td)/name)
        run(['c++','-O3','-std=c++20',str(root/f'rank-six-t8-{name}.cpp'),'-o',E[name]],check=True)
    for w,r,tests in [
        ('1','4',[('tight-four','6384 6384 6888 6888 6888 504 0')]),
        ('2','3',[('tight-eight','135 69 69 69 0'),('extra-eight','135 69 645 69 0')]),
        ('2','4',[('tight-four','2520 2520 2520 2520 2520 0 0'),
                  ('extra-four','2520 2520 18072 2520 2520 0 0')]),
    ]:
        bank=check_output([E['tight-root'],w,r],text=True)
        for stage,expected in tests:
            out=run([E[stage]],input=bank,text=True,capture_output=True,check=True).stdout.strip()
            assert out==expected,(w,r,stage,out,expected)
            print(w,r,stage,out,flush=True)
