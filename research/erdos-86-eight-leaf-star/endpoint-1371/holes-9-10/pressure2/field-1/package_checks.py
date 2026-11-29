from pathlib import Path
import re
ref=Path('CERTIFICATE-SHA256SUMS').read_text().splitlines()
assert len(ref)==1298
z=Path('VERIFIED.txt').read_text().splitlines()
assert len(z)==650 and z[-1]=='SUMMARY 649 of 649'
for i in range(649):
    aa,bb=ref[2*i:2*i+2]
    assert re.fullmatch(fr'[a-f0-9]{{64}} c{i:03}-p5\.cnf',aa)
    assert re.fullmatch(fr'[a-f0-9]{{64}} c{i:03}-p5\.lrat',bb)
    a,b=aa.split()[0],bb.split()[0]
    assert z[i].startswith(f'{i} 5 VERIFIED ')
    assert a in z[i] and b in z[i]
    m=re.search(r'verified RUP additions (\d+) deletions (\d+) c\d{3}-p5\.cnf verified RUP additions (\d+) deletions (\d+)$',z[i])
    assert m and m.group(1)==m.group(3) and m.group(2)==m.group(4)
print('checked manifest and independently agreed LRAT receipts for case indices 0..648')
