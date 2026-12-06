"""Fail closed unless the complete roster and every wider residue are accounted."""
from pathlib import Path
import json
def get(name):
    return json.loads(Path(name).read_text())
j,w,r=map(get,['SHALLOW-REPLAY.json','WIDE-REPLAY.json','RESIDUES.json'])
assert j['pending']==[],j['pending']
assert j['total']==5942178 and j['total']+1423474==7365652
assert j['residues']==len(r)
assert j['total']==j['direct']+j['adaptive']+len(r)
assert not w['residue'],w['residue']
assert w['adaptive']==len(r)==len(w.get('cert',[]))
assert sorted(q['key'] for q in w.get('cert',[]))==sorted(q['key'] for q in r)
assert all(7<=q['h']<=9 and q['L']>=0 and q['h']+q['L']<=43
           and q['checked']=={7:1343,8:25096,9:912356}[q['h']]
           for q in w.get('cert',[]))
assert w['comparisons']==sum(q['checked'] for q in w.get('cert',[]))
print(json.dumps({'strict':j['total'],'direct':j['direct'],
                  'adaptive':j['adaptive']+w['adaptive'],
                  'adaptiveComparisons':j['comparisons']+w['comparisons'],
                  'strictPlusHigher':7365652,'widthCertificates':w.get('cert',[])},indent=2))
