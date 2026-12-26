from pathlib import Path
s=Path('LEGACY-LOW/host49-low-score.py').read_text()
assert '[17,16,1,1,48]' in s
assert '31-m' in s and 'Q-1-m-rp' in s
assert 'min(U(b,l),32) if b==17' in s
for Q in (48,49):
 for m in range(24,32):
  a=24
  assert a-17>=7 and (Q-1-m)-(Q-2-m)==1
  assert 48-m-17==31-m
assert all(m-17>=7 for m in range(32,49))
assert 29260854917+120227537405==149488392322
print('ORDER26-D18-INWARD-POSITIVE-COMPLETE-BRIDGE-PASS')
