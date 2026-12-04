#!/usr/bin/env python3
"""Given the two independently generated logs, cross-check the shared exact values."""
from pathlib import Path
import ast,re
root=Path('.')
rb={}
for t in (root/'REPLAY.log').read_text().splitlines():
 if 'special reps' not in t or t.startswith('checked'):continue
 a=t.split()
 rb[tuple(map(int,a[:5]))]=tuple(map(int,a[5:8]))
assert len(rb)==159
fuzzy={}
for t in (root/'H15-HYBRID.log').read_text().splitlines():
 h=re.search(r'^\d+ (\[.*?\]) (\d+) (\[.*?\]) fail2 \w+ fail3 (\w+)',t)
 if not h:continue
 p=tuple(ast.literal_eval(h[1])); x=int(h[2]); b=ast.literal_eval(h[3])
 assert rb[p][0]==x and rb[p][1]<=b[0] and rb[p][2]<=b[1]
 fuzzy[p]=(x,b)
assert len(fuzzy)==159
indiv={}
for t in (root/'H15-EXACT-INDIV.log').read_text().splitlines():
 h=re.search(r'^\d+ (\[.*?\]) (\d+) (\[.*?\]) remain ',t)
 if not h:continue
 p=tuple(ast.literal_eval(h[1]));x=int(h[2]);b=ast.literal_eval(h[3])
 assert rb[p]==(x,b[0],b[1])
 indiv[p]=b
assert len(indiv)==53
assert all(sum(b)<x-30505 or p in indiv for p,(x,b) in fuzzy.items())
assert all(x-a-b>152532 for x,a,b in rb.values())
print('159 initial rows agreed; all 53 difficult rows independently matched exact fourth/fifth maxima')
