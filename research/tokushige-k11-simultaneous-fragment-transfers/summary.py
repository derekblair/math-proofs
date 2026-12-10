from pathlib import Path
import sys
covered=0;n=0;full=0;N=0;left=0
for l in Path(sys.argv[1]).read_text().splitlines():
 q,R,T,O,F,p=l.split();R,T,O,F,p=map(int,(R,T,O,F,p))
 assert T==R+O and R>=F>=0 and p>0 and sum(map(int,q.split(',')))==34
 covered+=F;n+=F>0;full+=F==R;N+=1;left+=R
assert (N,n,full,left,covered)==(479,465,410,1646883,1630701)
print('tested shapes',N,'positive increments',n,'fully certified residual shapes',full)
print('baseline residual on these shapes',left,'new profiles',covered)
print('coverage lower',115858224+covered,'out of',118030185,'uncertified upper',118030185-(115858224+covered))
