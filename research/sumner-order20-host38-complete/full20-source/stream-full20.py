#!/usr/bin/env python3
"""Run deterministic coarse→score→Hall; digest intermediate exact byte streams."""
from pathlib import Path
import subprocess,sys,threading,hashlib,json
l=int(sys.argv[1]);sk=sys.argv[2]
D=Path(sys.argv[3]);D.mkdir(parents=True,exist_ok=True)
B=Path(sys.argv[4]);mode=sys.argv[5] if len(sys.argv)>5 else 'batch'
P=[]
errors=[];meta={}
stderr=[(D/f'{l}-{name}.log').open('wb') for name in ('coarse','score','hall')]
hof=(D/f'{l}.hall').open('wb')
p0=subprocess.Popen([str(B/f'leaf-{mode}-{l}'),sk,'38'],stdout=subprocess.PIPE,stderr=stderr[0])
p1=subprocess.Popen([str(B/f'score-{l}'),sk,'/dev/stdin'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=stderr[1])
p2=subprocess.Popen([str(B/f'hall-{l}'),sk,'/dev/stdin'],stdin=subprocess.PIPE,stdout=hof,stderr=stderr[2])
def pump(tag,src,dst):
    H=hashlib.sha256();n=b=0
    try:
        while q:=src.read(1<<16):
            H.update(q);n+=q.count(b'\n');b+=len(q);dst.write(q)
    except Exception as e:errors.append(str(e))
    finally:
        try:dst.close()
        except Exception as e:errors.append(str(e))
        src.close()
    meta[tag]=(b,n,H.hexdigest())
T=[threading.Thread(target=pump,args=('raw',p0.stdout,p1.stdin)),
   threading.Thread(target=pump,args=('score',p1.stdout,p2.stdin))]
for t in T:t.start()
for t in T:t.join()
codes=[p.wait() for p in (p0,p1,p2)]
for f in stderr+[hof]:f.close()
assert not errors and codes==[0,0,0], (errors,codes)
def get(stage,key):
    t=[z for z in (D/f'{l}-{stage}.log').read_text().splitlines() if z.startswith(key+' ')]
    return list(map(int,t[-1].split()[1:]))
p0_check=get('coarse','COMPLETE');p1_check=get('score','SCORE-PREFIX');p2_check=get('hall','HEART-HALL')
assert p0_check[-1]==meta['raw'][1]==p1_check[0]
assert p1_check[3]==meta['score'][1]==p2_check[0]
q=(D/f'{l}.hall').read_bytes()
assert p2_check[3]==q.count(b'\n')
meta['hall']=(len(q),q.count(b'\n'),hashlib.sha256(q).hexdigest())
print(json.dumps({'tree':20,'host':38,'leaf':l,'stream_checks':meta},separators=(',',':')))
