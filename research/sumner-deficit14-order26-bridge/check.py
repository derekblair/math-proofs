import json,re
from collections import Counter
from pathlib import Path as P
def j(n):return json.loads(P(n).read_text())
def lines(n):return P(n).read_text().splitlines()
def native(n):
 return {int(e):(int(t),int(c),int(d),int(u)) for e,t,c,d,u in (re.match(r'(\d+) total (\d+) old (\d+) directed (\d+) unresolved (\d+)',s).groups() for s in lines(n))}
t=native('tail26.log'); assert sum(a for a,_,_,_ in t.values())==718447
assert sum(c for _,c,_,_ in t.values())==715443
assert sum(d for _,_,d,_ in t.values())==3004 and not any(u for _,_,_,u in t.values())
a=native('literal26.log')
assert sum(d for _,_,d,_ in a.values())==10481139 and sum(u for _,_,_,u in a.values())==14569
outer=j('outer-adaptive26.json')
assert len(lines('OUTER-RESIDUE.ndjson'))==outer['count']==outer['pass']==14569
assert outer['comparisons']==62259 and not outer['open']
assert outer['hist']=={'3':784,'4':13407,'5':371,'6':7}
assert dict(Counter(x['e'] for x in map(json.loads,lines('OUTER-RESIDUE.ndjson'))))=={0:14363,2:118,3:40,4:48}
assert {int(e):r['count'] for e,r in outer['byEx'].items()}=={e:u for e,(_,_,_,u) in a.items() if u}
m=re.search(r'TOTAL (\d+) (\d+) (\d+) (\d+)',P('unrooted13-24.log').read_text())
assert tuple(map(int,m.groups()))==(1993791,22859159,1980298,22721650)
inner,last=j('inner-adaptive26.json'),j('inner-last.json')
assert inner['strictResidue']==137509 and inner['groupResidue']==13493
assert inner['adaptiveRooted']==137503 and inner['adaptiveGroups']==13491
assert inner['hist']=={'3':14884,'4':120000,'5':2184,'6':435}
assert inner['comparisons']==60008 and inner['unresolved']==6
assert len(lines('unrooted13-24.ndjson'))==13493
assert sum(x['weight'] for x in map(json.loads,lines('unrooted13-24.ndjson')))==137509
assert [json.loads(s) for s in lines('inner-last.ndjson')]==inner['open']
assert last['adaptiveRooted']==6 and last['adaptiveGroups']==2 and last['comparisons']==50192
assert last['hist']=={'8':6} and not last['open']
H=sum((428720,1045377,4156676,332032,22721650,137503,6))
assert H==28821964
assert sum((84717442,37914993,H,10481139,14569))==161950107
assert 161950107+38316397-3==200266501
print('Order 26: structural 84,717,442 words (large-q tail 718,447); centered +37,914,993.')
print('High e9–12: +28,821,964; b13 width8 passes both final groups at 24 seats.')
print('Low e≤8: +10,481,139 directed +14,569 adaptive at host 49, zero unresolved.')
print('Strict 161,950,104 reversal classes after minus-three; 200,266,501 qualifying.')
