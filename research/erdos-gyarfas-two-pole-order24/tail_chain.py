#!/usr/bin/env python3
"""Optional parallel re-slicing of a quiescent unfinished eg-shards-v1 run."""
import argparse, fcntl, hashlib, json, os, re, subprocess, sys
from contextlib import ExitStack
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument("action",choices=["init","audit"])
p.add_argument("parent",type=Path)
p.add_argument("tail",type=Path)
p.add_argument("--strict",action="store_true")
p.add_argument("--upstream",required=True,type=Path)
a=p.parse_args()
def sha(x):return hashlib.sha256(x).hexdigest()
def read(path):
    data=path.read_bytes()
    h,*rows=data.decode().splitlines()
    m,n,j,sl,ns,lf,w,hit=h.split()
    assert m=="eg-cursor-v1" and int(w)>=0 and int(hit) in (0,1)
    assert len(rows)==int(w)+int(hit)
    return data, int(n),int(j),int(sl),int(ns),int(lf),int(w),int(hit),rows
header, *idxs=(a.parent/'manifest').read_text().splitlines()
magic,n,_,nn,prep=header.split()
assert magic=="eg-shards-v1" and len(idxs)==int(nn)
n=int(n);prep=int(prep)
ids=list(range(len(idxs)))
assert [int(s.split()[0]) for s in idxs]==ids
here=Path(__file__).resolve().parent

with ExitStack() as held:
  for j in ids:
    f=held.enter_context((a.parent/"cursors"/f"{j}.lock").open("ab"))
    fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB)
  # Locks are held: no concurrent original-tail driver can advance these offsets.
  audit=subprocess.run([sys.executable,str(here/'tail.py'),'audit',str(a.upstream),str(a.parent)],check=True,capture_output=True,text=True)
  print(audit.stdout,end="",flush=True)
  up_trace=re.search(r'^TAIL COMBINED .* slices=(\d+) nodes=(\d+) leaves=(\d+) prep=(\d+)$',audit.stdout,re.M)
  assert up_trace
  prior=list(map(int,up_trace.groups()))
  assert prep==0
  token={"upstream_manifest_sha256":sha((a.upstream/'manifest').read_bytes()),"upstream_anchor_sha256":sha((a.parent/'coverage.json').read_bytes()),"format":"eg-tail-v1","manifest_sha256":sha((a.parent/'manifest').read_bytes()),"parents":[],"children":[]}
  anchors=[]; offsets=[]
  for j in ids:
    data,n2,j2,sl,ns,lf,w,hit,rows=read(a.parent/"cursors"/str(j))
    assert (n2,j2,hit)==(n,j,0)
    anchors.append((sl,ns,lf))
    token['parents'].append([j,sha(data),w])
    for k,row in enumerate(rows):
      token['children'].append([j,k,sha((row+'\n').encode())])
      offsets.append(row)
  width=max(1,len(offsets).bit_length())
  sm=f"eg-shards-v1 {n} {max(4,len(offsets))} {len(offsets)} 0\n"
  sm+="".join(f"{j} 0 _{j:0{width}b}\n" for j in range(len(offsets)))
  if a.action=='init':
    assert not a.tail.exists() and offsets, "fresh directory and unfinished started parent required"
    stage=a.tail.with_name(a.tail.name+f".stage.{os.getpid()}")
    (stage/'roots').mkdir(parents=True,exist_ok=False)
    (stage/'cursors').mkdir()
    for j,row in enumerate(offsets): (stage/'roots'/str(j)).write_text(row+'\n')
    (stage/'manifest').write_text(sm)
    (stage/'coverage.json').write_text(json.dumps(token,sort_keys=True)+'\n')
    stage.rename(a.tail)
  assert (a.tail/'manifest').read_text()==sm
  assert json.loads((a.tail/'coverage.json').read_text())==token
  part=done=found=unstarted=0
  assert all(x>=y for x,y in zip(prior, map(sum,zip(*anchors))))
  results=prior[:3]; prep=prior[3]
  for j,row in enumerate(offsets):
    assert (a.tail/'roots'/str(j)).read_bytes()==(row+'\n').encode()
    c=a.tail/'cursors'/str(j)
    if not c.is_file():unstarted+=1;continue
    _,n2,j2,sl,ns,lf,w,hit,_=read(c)
    assert (n2,j2)==(n,j)
    for k,v in enumerate([sl,ns,lf]): results[k]+=v
    if hit:found+=1
    elif w:part+=1
    else:done+=1
  result=subprocess.run([sys.executable,str(here/'snapshot.py'),str(a.tail)],text=True)
  print(f"TAIL COMBINED n={n} parent_roots={len(ids)} tail_roots={len(offsets)} done={done} active={part} unstarted={unstarted} found={found} slices={results[0]} nodes={results[1]} leaves={results[2]} prep={prep}",flush=True)
  if result.returncode:sys.exit(result.returncode)
  if a.strict and done!=len(offsets):sys.exit(2)
