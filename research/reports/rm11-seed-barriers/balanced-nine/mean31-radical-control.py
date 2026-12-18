"""Compare bounded mean experiment with rebuilt baseline and sealed output."""
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

baseline, fast = [Path(p).resolve() for p in sys.argv[1:]]
print("chart trial version wall user sys")
for j,w in ((69,67),(83,79),(87,73)):
    d = Path(f"k10-12/checkpoints/{j}-11-0-8-m31-right-three-planes")
    block = (d/"sealed/block-aaaaaa").read_bytes()
    expected = (d/"block-aaaaaa.log").read_bytes()
    for trial,mode in enumerate(("base","fast","fast","base")):
        start = time.perf_counter()
        u0 = resource.getrusage(resource.RUSAGE_CHILDREN)
        r = subprocess.run([baseline if mode=="base" else fast,"11",str(w),
                            "7","0","1",f"k10-12/rep-11-7-{j}.base"],input=block,
                           capture_output=True,check=True,env=dict(os.environ,W14_TOTAL="12"))
        elapsed = time.perf_counter()-start
        u1 = resource.getrusage(resource.RUSAGE_CHILDREN)
        assert r.stdout==expected and not r.stderr, (j,mode,r.stderr[:200])
        print(j,trial,mode,f"{elapsed:.6f}",f"{u1.ru_utime-u0.ru_utime:.6f}",
              f"{u1.ru_stime-u0.ru_stime:.6f}",flush=True)
