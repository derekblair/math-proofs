from pathlib import Path
import json
from chart_forms import R,cover,literal_lift,verify_square
D=json.loads(Path(__file__).with_name('holdouts.json').read_text())
assert set(D)=={'1:531441','1:5845851','8:61236'}
for key,t in sorted(D.items()):
    i,v=map(int,key.split(':'))
    Y=literal_lift(cover(R[i]),tuple(v//3**j%3 for j in range(16)))
    verify_square(Y,t)
    assert t[0]==8 and sorted(len(p)-1 for p in t[3:])==[3,13]
print('three exact scale-8 odd-split holdout embeddings')
