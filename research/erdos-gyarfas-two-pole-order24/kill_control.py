#!/usr/bin/env python3
"""Kill a worker after its first committed slice; verify resumable order-19 count."""
from pathlib import Path
import subprocess, tempfile, time
base=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as name:
    p=Path(name)
    exe=base/"shard"
    subprocess.run([exe,"init","19",p,"64"],check=True)
    subprocess.run([exe,"run","19",p,"46","100000"],check=True)
    cur=p/"cursors"/"46"
    old=cur.read_bytes()
    x=subprocess.Popen([exe,"run","19",p,"46","1000000000000"],stdout=subprocess.DEVNULL)
    time.sleep(.05)
    assert x.poll() is None, "worker did not remain running for interrupt"
    x.kill(); x.wait()
    assert cur.read_bytes()==old, "an interrupted uncommitted slice altered the cursor"
    p2=Path(p)/"uninterrupted"
    subprocess.run([exe,"init","19",p2,"64"],check=True)
    for dst in (p,p2):
        subprocess.run([exe,"run","19",dst,"46","1000000000000"],check=True)
    H=[(dst/"cursors"/"46").read_text().split() for dst in (p,p2)]
    assert H[0][4:]==H[1][4:]==["114125269","16","0","0"]
print("PASS SIGKILL: exact cursor retained and resumed same 114,125,269 DFS nodes / 16 test leaves for order19 shard46.")
