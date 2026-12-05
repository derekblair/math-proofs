import re,json
from pathlib import Path
words = set(Path('STATUS-309.csv').read_text().strip().split(','))
easy = set(Path('STATUS-EASY80.csv').read_text().strip().split(','))
sk = Path('SKELETON-309.log').read_text()
rows = re.findall(r'^(\d{6}) (\d+) (\d+) (\d+)$',sk,re.M)
assert len(rows)==309==len(words) and {w for w,*_ in rows}==words
s={w:(int(r),int(c),int(l)) for w,r,c,l in rows}
zeros={w for w,(a,b,c) in s.items() if b==0}
assert len(zeros)==30 and not (zeros&easy)
p = Path('PACKET-EASY80.log').read_text()
r = re.findall(r'^9-9-10-10 statuses (\d+) packet mode ([01]) raw (\d+) .* unique (\d+) sha256 ([0-9a-f]{64})$',p,re.M)
cols={int(i):{w:(int(t),int(u),h) for w,m,t,u,h in r if int(m)==i} for i in range(2)}
assert len(r)==160 and set(cols[0])==easy==set(cols[1]) and cols[0]==cols[1]
assert all(t==s[w][0] and u==0 for w,(t,u,h) in cols[0].items())
c=[(w,int(m),json.loads(k)) for w,m,k in re.findall(r'^9-9-10-10 statuses (\d+) completion mode ([01]) (\{.*\})$',p,re.M)]
assert len(c)==160 and all(not v for _,_,k in c for v in k.values())
assert all(x in p for x in ('Fano flag positive signed typed-completion passes mode 0','Fano flag positive signed typed-completion passes mode 1','PASS scoped packet and typed completion replay 9-9-10-10'))
print('skeleton',len(rows),*[sum(x[j] for x in s.values()) for j in range(3)],'new chart-zero',len(zeros))
print('packet',len(easy),sum(s[w][0] for w in easy),'raw',sum(s[w][1] for w in easy),'rough chart-positive','no seeds, Fano in both modes')
print('combined excluded words',664+len(zeros)+len(easy),', pending', len(words)-len(zeros)-len(easy))
