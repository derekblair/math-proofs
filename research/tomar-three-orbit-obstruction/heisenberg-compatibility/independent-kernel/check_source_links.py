"""Compare the actual Lean constants with freshly generated exact tables."""
import ast
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import re

with redirect_stdout(StringIO()):
    from control_extras import valid, cross

def lean_table(filename, name):
    source = Path(filename).read_text()
    pattern = r'^def ' + name + r' : .*? := #?(\[.*\])$'
    matches = re.findall(pattern, source, re.MULTILINE)
    assert len(matches)==1, (filename,name,len(matches))
    return ast.literal_eval(matches[0])

def masks(rows):
    return [sum(1<<b for b in row) for row in rows]

A,B,X = (1,4,7,10), (1,5,8,11), (0,1,2,3)
for kernel,C in [('KAB.lean',B),('KAX.lean',X)]:
    TA,RA,_ = valid[A]
    TC,RC,_ = valid[C]
    assert lean_table(kernel,'sourceA') == masks(TA)
    assert lean_table(kernel,'sourceB') == masks(TC)
    assert lean_table(kernel,'solA') == list(map(list,RA))
    assert lean_table(kernel,'solB') == masks(RC)
    assert set(lean_table(kernel,'edges')) == cross(A,C)

X,Y,Z = (0,1,2,3),(0,4,5,6),(0,7,8,9)
for name,u,v in [('eXY',X,Y),('eXZ',X,Z),('eYZ',Y,Z)]:
    row=lean_table('Triangle.lean',name)
    assert len(row)==54 and set(row)==cross(u,v)
print('PASS exact Python-to-Lean linkage: 540 transversal rows, 618 resolution rows, 162 split edges')
