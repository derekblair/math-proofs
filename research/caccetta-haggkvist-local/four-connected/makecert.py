from strong import *
import json
def enc(t):
 if t[0]=='dual':
  return ('dual',[str(w)for w in t[1]])
 if t[0]=='branch':
  return ('branch',t[1],[enc(s)for s in t[2]])
 raise AssertionError(t)
whole=[]
for bl,s,B in candidates():
 tree=dfs(B,list(masks_with_ext(bl,B)))
 whole.append((bl,s,enc(tree)))
open('certs.json','w').write(json.dumps(whole,separators=(',',':'))+'\n')
