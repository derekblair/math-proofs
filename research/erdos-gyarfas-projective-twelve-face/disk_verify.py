from fractions import Fraction as F
from pathlib import Path
from disk_model import cases,N
import json
cert={}
for line in Path('DISK.jsonl').read_text().splitlines():
 k,raw=json.loads(line);assert k not in cert;cert[k]=raw
n=0
for tag,U,B,R,T in cases():
 raw=cert.pop(tag);v={i:F(s)for i,s in raw}
 assert len(v)==len(raw)
 assert all(isinstance(i,int) and 0<=i<len(U)+len(R) for i in v)
 assert all(y>=0 for i,y in v.items() if i<len(U))
 assert all(sum((U+R)[i][j]*v[i] for i in v)>=0 for j in range(N))
 assert sum((B+T)[i]*v[i]for i in v)<=-1
 n+=1
assert not cert
print(n,'exact impossible triangular disks / entirely clean closed cases')
