# Round 37: the IP-first kills that carry no MARGIN verdict (191) and the 5 MARGIN-only kills; dump profiles as JSON.
import pickle,sys,json
sys.path.insert(0,'../r21')
from g6_enum import key
P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); V=pickle.load(open('/var/tmp/e934/r28_verdicts.pkl','rb'))
L={key(p):p for p in P if key(p) in V}
def js(p): return dict(cp2=p['cp2'],cp3=p['cp3'],e=p['e'],lam2=p['lam2'],n111=p['n111'],n222=p['n222'],n333=p['n333'],types=[[list(t),c] for t,c in p['types']],E=[[list(a),b] for a,b in p['E'].items() if b])
ip=[js(L[k]) for k,v in V.items() if v and v[0]=='IP' and 'MARGIN' not in v]
ipm=[js(L[k]) for k,v in V.items() if v and v[0]=='IP' and 'MARGIN' in v]
mg=[js(L[k]) for k,v in V.items() if v==['MARGIN']]
json.dump(dict(ip=ip,ip_margin=ipm,margin=mg),open('profiles37.json','w'))
print(len(ip),len(ipm),len(mg))
