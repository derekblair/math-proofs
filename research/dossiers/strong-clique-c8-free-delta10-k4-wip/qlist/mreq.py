# Mreq(e) = min over F-classes and abstraction-bad minimal vectors m (at e_out = e) of max(m). QH closes (Q,F) for every F
# iff Q has no admissible pair and A(Q) < Mreq(e) (qfilter43b rule). native, Neon review pending.
import json, sys, os
sys.path.insert(0,'/workspace/research/STRC6/k4d10/search')
os.chdir('/workspace/research/STRC6/k4d10/search')
src=open('qfilter43b.py').read().split("closed=[]; openjobs=[]")[0]
exec(src)
M={e:min(max(m) for vecs in BV[e].values() for m in vecs) for e in BV}
print(M); json.dump(M,open('../qlist/mreq.json','w'))
