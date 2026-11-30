# Cross-checks batch mode against individual calls (separate process).
from subprocess import run
from pathlib import Path
from audit import RELATIONS
for s in RELATIONS:
    A=list(map(int,Path(s+'-orbit-masks.txt').read_text().splitlines()))
    picks=[A[0],A[len(A)//3],A[len(A)*2//3],A[-1]]
    result=run(['./cut-generator',s,'--count'],input=''.join(f'{m}\n' for m in picks),text=True,capture_output=True,check=True)
    one=[]
    for m in picks:
        for f in [0,1]:
            for k in range(9):
                a=run(['./cut-generator',s,str(k),str(m),str(f)],text=True,capture_output=True,check=True)
                one.append(a.stderr)
    assert result.stderr==''.join(one)
    print(s,len(one),'shape/mask/side strata exactly match isolated-process generation')
