from pathlib import Path
import hashlib,sys,json
X,Y=map(Path,sys.argv[1:])
def digest(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        while b:=f.read(1<<20):h.update(b)
    return h.digest()
assert (X/'SHARDS.tsv').read_bytes()==(Y/'SHARDS.tsv').read_bytes()
f=0
contracts=['.raw','.score','.hall','.coarse.log','.score.log','.hall.log','.meta','.ada.log']
for l,a,b,g,sk in (z.split() for z in (X/'SHARDS.tsv').read_text().splitlines()):
    p=f'runs/L{l}-{a}'
    for s in contracts:
        assert digest(X/(p+s))==digest(Y/(p+s)),(p,s)
    def lit(q): return {(x['i'],x['m']) for x in map(json.loads,q.read_text().splitlines())}
    assert lit(X/(p+'.open'))==lit(Y/(p+'.open')),p
    f+=1
print('COLD MATCH exact unbatched raw/score/Hall/open IDs all',f,'shards, alternate signed re-key')
