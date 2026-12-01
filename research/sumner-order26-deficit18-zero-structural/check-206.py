import json
from pathlib import Path
r=json.loads(Path('OUTWARD-REPAIR3-AFTER-H8.log').read_text().splitlines()[-1])
assert r['extraByType']=={'1+15:0':15476230,'1+15:1':3275461,'16:0':238607729,'16:1':52722661}
assert r['longgain']=={'1+15':3892173,'16':65925097}
a=31813837-15476230-3275461-3892173
b=263255187-65925097
assert (a,b,a+b)==(9169973,197330090,206500063)
assert 295069024-a-b==88568961
# Tight ranges in the terminal split and preliminary scores.
for m in range(26,48):assert (76-m+3)//4>=8
for m in range(26,49):assert (76-m+3)//4>=7
assert (1128-21*48+3)//4==30
print('ACTUAL-HOST49-D18-ZERO-STRUCTURAL-206500063-PARTIAL-PASS')
