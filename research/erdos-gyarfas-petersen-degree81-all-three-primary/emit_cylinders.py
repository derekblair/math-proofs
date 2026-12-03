"""Validate every literal chart and emit its independently derived linear conditions."""
from pathlib import Path
import gzip,json
from check_cylinders import cover,R,literal_lift,verify_square,chart_forms
D=json.loads(gzip.decompress(Path(__file__).with_name('cylinders.json.gz').read_bytes()))
print(len(D))
for i,data in sorted(D.items(),key=lambda p:int(p[0])):
    X=cover(R[int(i)])
    print(i,len(data))
    for code,cert in data:
        assert 0<code<3**16
        w=tuple(code//3**j%3 for j in range(16))
        verify_square(literal_lift(X,w),cert)
        A,B=chart_forms(X,cert)
        print(code,len(A),len(B))
        for r in set(A)|set(B):
            assert len(r)==16
        for r in sorted(A):
            assert sum(a*b for a,b in zip(r,w))%3==0
            print(*r)
        for r in sorted(B):
            assert sum(a*b for a,b in zip(r,w))%3!=0
            print(*r)
