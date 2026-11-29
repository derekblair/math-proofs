"""Check the unrestricted / symmetry reduction counts and the terminal projection summary."""
from pathlib import Path
import re
raw=[0,0,6,77360,96440,0,0,54]
bases=[0,0,2,8604,10724,0,0,6]
pc=[769,814,625,751,589,679,526,652]
trans=[0,0,17,64616,13270,0,0,15]
large=[0,0,0,12,2,0,0,2]
for i in range(8):
 def log(name):
  return list(filter(None,Path(f'cyclic{i}.{name}').read_text().splitlines()))
 pat=r'cyclic[0-7]\.sts parallel (\d+) steps \d+ orbit atoms \d+ raw resolutions (\d+) normalized (\d+)'
 actuals=tuple(map(int,re.fullmatch(pat,log('unrestricted')[0]).groups()))
 counts=tuple(map(int,re.fullmatch(pat,log('resolutions')[0]).groups()))
 c=log('cert')
 zs=[z for z in c if z.startswith('LARGE ')]
 actual_proj=c[-1].split()
 assert actuals==(pc[i],raw[i],0)
 assert counts==(pc[i],raw[i],bases[i])
 assert len(zs)==large[i] and len(log('kts'))==bases[i]
 assert int(actual_proj[2])==715*bases[i] and int(actual_proj[5])==trans[i]
 assert actual_proj[-8:]==['cover','all','0','orth','0','bases','with','orth','0'][-8:]
 for row in zs:
  _,k,h,n,miss,deficit=row.split(' :')[0].split()
  assert 0<=int(miss)<117 and int(deficit)>0 and int(n)>=9
 print('cyclic STS',i,'parallel classes',pc[i],'raw',raw[i],'mod translations',bases[i],
       'mask cases',715*bases[i],'nonempty',trans[i],'>=9',large[i],'uncovered: all')
print('PASS',sum(raw),'unrestricted base resolutions,',sum(bases),'mod translations,',
      715*sum(bases),'masks,',sum(trans),'nonempty,',sum(large),'large, none admits an orthogonal resolution')
