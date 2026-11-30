"""Independently replay order-ten spectra and the exact minimum fixtures."""
import runpy
from pathlib import Path
from random import Random
from sys import argv
here=Path(__file__).resolve().parent
a=runpy.run_path(str(here.parent/"sheehan-six-cut"/"audit-six.py"))
out=Path(argv[1])
wanted={6:"processed 116 distinct profiles 88",
        7:"processed 897 distinct profiles 499",
        10:"processed 822138 distinct profiles 311483"}
for k,s in wanted.items():
    assert (out/f"status-{k}.txt").read_text().strip()==s
for k,j,p in ((6,837500440,877136128),(7,4801434576,4973760544)):
    f=out/f"join-{k}-10.txt"
    assert f.read_text().splitlines()[-1]==f"terminal variants 32 joined {j} proposed {p} best 16"
    a["check"](f)
ls=(out/"profiles-10.txt").read_text().splitlines()
assert len(ls)==311483
rng=Random(251112)
for row in rng.sample(ls,96):
    z=list(map(int,row.split()))
    p=a["local"](*a["part"](z[:2]+z[3:13]))
    assert p==z[13:] and sum(p)==z[2]
print("96 independent order-ten literal spectrum replays")
