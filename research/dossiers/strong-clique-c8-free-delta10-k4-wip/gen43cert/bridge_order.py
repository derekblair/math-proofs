#!/usr/bin/env python3
# Topological order of the K4D10G (4,3)-bridge modules (everything Cell43.Axioms43 needs that rebuild_all.sh's earlier
# K4D10G loops and V/NC loops do not already build), with a KGen flag (module transitively imports KGen/K4D10M).
# Writes lean/bridge_modules.txt as lines "<module> <0|1>". native, Neon review pending.
import re,os
S='/workspace/research/STRC6/k4d10/lean/src'
done=set('K4D10G.'+m for m in 'Check Cert CtxT PathSpec TabSpec UpSpec UPathG UPathS World R1 Bits W Count Sound SoundAx'.split())
def imps(m):
    p=os.path.join(S,m.replace('.','/')+'.lean')
    if not os.path.exists(p): return None
    return re.findall(r'^(?:public )?import (\S+)',open(p).read(),re.M)
order=[];seen={};kg={}
def visit(m):
    if m in seen: return kg.get(m,False)
    seen[m]=1; I=imps(m)
    if I is None: kg[m]=m.startswith('KGen') or m.startswith('K4D10M'); return kg[m]
    k=False
    for i in I:
        if i.startswith('Mathlib') or i.startswith('Init') or i.startswith('Lean') or i.startswith('Std'): continue
        k|=visit(i)
    kg[m]=k
    if m.startswith('K4D10G.') and m not in done and not re.match(r'K4D10G\.V\.(V\d+\.|NC\d+$|All$)',m): order.append(m)
    return k
visit('K4D10G.Cell43.Axioms43')
open('/workspace/research/STRC6/k4d10/lean/bridge_modules.txt','w').write(''.join('%s %d\n'%(m,kg[m]) for m in order))
print(len(order), sum(kg[m] for m in order))
