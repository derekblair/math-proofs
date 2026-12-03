#!/usr/bin/env python3
"""Exact finite completion of the regular metabelian cube cover theorem."""
import contextlib
import io
import json
from pathlib import Path
import runpy
import subprocess
D=Path(__file__).resolve().parent

def load(repo_name,work_name):
    return next(p for name in (repo_name,work_name) if (p:=D.parent/name).is_dir())

def run(name,args,source):
    subprocess.run(['node',str(D/name),*(str(v)for v in args)],input=json.dumps(source),text=True,check=True)

scope=runpy.run_path(str(D/'orient.py'))
P=sorted(scope['oriented'])
assert sum(z[0]=='theta'for z in P)==39 and sum(z[0]=='b1'for z in P)==21
expect_root=[[3,2,4,3],[5,1,4,2],[7,1,6,3],[13,1,12,2]]
for A in expect_root:run('verify-roots.cjs',A,P)

# Recompute the local exceptional marker roots from the earlier atlas.
small=load('erdos-gyarfas-ladder-small-cyclic-scalar-atlas','ladder-small-scalar-publish')
low=load('erdos-gyarfas-ladder-cyclic-scalar-through-fifteen','ladder-orders-three-four-publish')
with contextlib.redirect_stdout(io.StringIO()):
    A=runpy.run_path(str(low/'verify.py'))['bad']
B=json.loads((small/'charts.json').read_text())['residual']
bad={(h,q,u,t,p,x)for h,q,u,t,p,d,x in A if h in ('theta','b1')}
bad|={(h,q,u,t,p,x)for h,q,u,t,p,x in B if h in ('theta','b1')}
payload=dict(pairs=P,obstruction=sorted(bad))
markers=json.loads((D/'markers.json').read_text())
assert [a['count']for a in markers]==[60,175,385,239,2238,0,10,3422,0,16,0,0]
for a in markers:run('verify-markers.cjs',a['field'],payload)
assert sum(r['count']for r in markers)==6545
print('all 6545 finite field-marker certificates verified')
