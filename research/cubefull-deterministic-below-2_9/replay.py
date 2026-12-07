#!/usr/bin/env python3
import ast
import gzip
import json
import re
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

rate = Fraction(11111, 50000)
assert rate < Fraction(2, 9)
root = Path(sys.argv[1]).resolve()
subprocess.run(["sha256sum", "-c", "SOURCE.sha256"], cwd=root, check=True, stdout=subprocess.DEVNULL)
report=[]
with tempfile.TemporaryDirectory() as work:
    for case in range(12):
        original=root/"tape2_9"/f"{case}.json.gz"
        with gzip.open(original,"rt") as f:
            cert=json.load(f)
        assert cert["case"]==case and Fraction(cert["threshold"])==Fraction(2,9)
        cert["threshold"]=str(rate)
        updated=Path(work)/original.name
        with gzip.GzipFile(updated,"wb",mtime=0) as f:
            f.write(json.dumps(cert,separators=(",",":")).encode())
        mode="half-safe" if case in {2,4,8} else "events"
        result=subprocess.run([sys.executable,str(root/f"replay-{mode}.py"),str(updated)],cwd=root,check=True,text=True,capture_output=True)
        receipt=result.stdout.splitlines()[-1]
        match=re.fullmatch(r"EXACT CERTIFIED (\S+) case (\d+) Counter\((\{.*\})\) max depth (\d+) strict face thickness ([0-9/]+)",receipt)
        assert match and Fraction(match[1])==rate and int(match[2])==case,receipt
        stats=ast.literal_eval(match[3])
        report.append((case,stats["lp"],stats["exact infeasible"],stats["nodes"],int(match[4]),Fraction(match[5])))
for line in report:
    print(*line)
print("ACCEPT",rate,sum(x[1] for x in report),sum(x[2] for x in report),sum(x[3] for x in report),max(x[4] for x in report),min(x[5] for x in report))
