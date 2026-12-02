import json,collections,itertools
from qh43 import *
ext=json.load(open('../../search/ext43.json'))
print(ext[0],ext[1][:3] if len(ext[1])<5 else '')
q43=json.load(open('../../search/qfilter43b.json'))
print({k:len(v) for k,v in q43.items()}, str(q43['open'][:2])[:300], str(q43['closed'][:2])[:300])
def canonF(Fedges):  # doc F = non-edges set; convert to canonical G=complement
    G=[p for p in pairs4 if list(p) not in [list(x) for x in Fedges]]
    return canon4(G)
doc=collections.Counter(); docopen=collections.Counter()
for name,F,*_ in q43['closed']: doc[(name.split('_')[0],int(name.split('_')[1]),canonF(F))]+=1
for name,F in q43['open']:
    p=name.split('_'); docopen[(p[0],int(p[1]) if len(p)>2 else -1,canonF(F))]+=1
print('doc open by prefix',collections.Counter(k[0] for k in docopen.elements()))
gs=[nx.from_graph6_bytes(l.strip().encode()) for l in open('q7.g6')]
mine=collections.Counter(); mineopen=collections.Counter(); nobad=collections.Counter()
for G in gs:
    e=G.number_of_edges(); A,adm=Qinfo(G)
    for g4 in graphs4:
        cap,need,bad=bad_vectors(list(g4),e)
        if bad is None: continue
        if not bad: nobad[(e,g4)]+=1; continue
        if (not adm) and all(max(m)>A for m in bad): mine[('C7',e,g4)]+=1
        else: mineopen[('C7',e,g4)]+=1
print('closed match:',mine==Counter(doc) if False else (mine==collections.Counter({k:v for k,v in doc.items() if k[0]=='C7'})))
docopen7=collections.Counter({k:v for k,v in docopen.items() if k[0]=='C7'})
print('open7 mine',sum(mineopen.values()),'doc',sum(docopen7.values()),'equal:',mineopen==docopen7)
print('nobad C7 jobs',sum(nobad.values()))
for k in sorted(set(mineopen)|set(docopen7)):
    if mineopen[k]!=docopen7[k]: print(k,mineopen[k],docopen7[k])
