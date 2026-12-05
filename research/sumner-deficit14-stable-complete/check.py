import json,re
from collections import Counter
from pathlib import Path as P
def j(n):return json.loads(P(n).read_text())
def lines(n):return P(n).read_text().splitlines()
def native(n):
    return {int(e):(int(t),int(c),int(d),int(u)) for e,t,c,d,u in (re.match(r'(\d+) total (\d+) old (\d+) directed (\d+) unresolved (\d+)',s).groups() for s in lines(n))}
t=native('tail14.log'); assert sum(a for a,_,_,_ in t.values())==141491
assert sum(c for _,c,_,_ in t.values())==141155
assert sum(d for _,_,d,_ in t.values())==336 and not any(u for _,_,_,u in t.values())
a=native('multi14.log'); assert a==native('literal14.log') and lines('multi14.log')==lines('literal14.log')
assert sum(d for _,_,d,_ in a.values())==10481139 and sum(u for _,_,_,u in a.values())==14569
outer=j('outer-adaptive14.json')
assert len(lines('OUTER-RESIDUE.ndjson'))==outer['count']==outer['pass']==14569
assert outer['comparisons']==62259 and not outer['open']
assert outer['hist']=={'3':784,'4':13407,'5':371,'6':7}
assert dict(Counter(x['e'] for x in map(json.loads,lines('OUTER-RESIDUE.ndjson'))))=={0:14363,2:118,3:40,4:48}
assert {int(e):r['count'] for e,r in outer['byEx'].items()}=={e:u for e,(_,_,_,u) in a.items() if u}
m=re.search(r'TOTAL (\d+) (\d+) (\d+) (\d+)',P('unrooted13.log').read_text())
assert tuple(map(int,m.groups()))==(1418423,15817903,1414171,15775841)
inner,last=j('inner-adaptive14.json'),j('inner-last.json')
assert inner['strictResidue']==42062 and inner['groupResidue']==4252
assert inner['adaptiveRooted']==42056 and inner['adaptiveGroups']==4250
assert inner['hist']=={'3':5212,'4':35529,'5':1150,'6':165}
assert inner['comparisons']==19860 and inner['unresolved']==6
assert len(lines('unrooted13.ndjson'))==4252
assert sum(x['weight'] for x in map(json.loads,lines('unrooted13.ndjson')))==42062
assert [json.loads(s) for s in lines('inner-last.ndjson')]==inner['open']
assert last['adaptiveRooted']==6 and last['adaptiveGroups']==2 and last['comparisons']==50192
assert last['hist']=={'8':6} and not last['open']
assert sum((84717442,47412889,1045377,2460788,15775841,42056,6,10481139,14569))==161950107
assert 161950107+38316397==200266504
print('Structural 84,717,442 (tail 141,491); centered +47,412,889.')
print('High e10–12: +19,324,068, b13 width8 solves both final groups.')
print('Low e≤8: +10,481,139 directed +14,569 adaptive, zero unresolved.')
print('Stable strict 161,950,107; all qualifying 200,266,504, n≥27.')
