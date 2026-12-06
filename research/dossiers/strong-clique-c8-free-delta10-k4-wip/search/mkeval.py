import json, random
from gen43 import check, QD
random.seed(3)
r=json.load(open('ext43.json')); cases=[]
for name,F,_,bad in r:
    if bad: cases.append((name,F,bad[0]))
random.shuffle(cases); cases=cases[:12]
for name,F,_,bad in r[:233:25]:
    cases.append((name,F,[1,1,1,1])); cases.append((name,F,[2,1,2,1]))
lines=["import K4D10C.Check43","open K4D10C"]
exp=[]
for name,F,m in cases:
    q,cq=QD[name]; py=check([tuple(e) for e in F],m,q,cq) is not None
    exp.append(py)
    lines.append(f"#eval check43 {q} {json.dumps([list(e) for e in cq]).replace('[','(').replace(']',')').replace('((','[(').replace('))',')]') if cq else '[]'} {json.dumps(F).replace('[','(').replace(']',')').replace('((','[(').replace('))',')]') if F else '[]'} {m}")
open('../lean/src/K4D10C/Eval.lean','w').write('\n'.join(lines)+'\n')
json.dump(exp,open('eval_expected.json','w')); print(len(cases),exp)
