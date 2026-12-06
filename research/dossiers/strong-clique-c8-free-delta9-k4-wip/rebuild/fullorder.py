# full topological build order of the import closure of K4D9F.AxFinal over lean_probe/src (incl. symlinked K4D10*/KGen/KGLow)
import os, re, sys
SRC='/workspace/research/STRC6/k4d9/lean_probe/src'; sys.setrecursionlimit(200000)
imp={}
def p(m): return os.path.join(SRC, m.replace('.','/')+'.lean')
st=['K4D9F.AxFinal']
while st:
    m=st.pop()
    if m in imp or not os.path.exists(p(m)): continue
    ds=re.findall(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)', open(p(m)).read(), re.M)
    imp[m]=[d for d in ds if os.path.exists(p(d))]; st+=imp[m]
order=[]; done=set()
def v(m):
    if m in done: return
    done.add(m)
    for d in imp[m]: v(d)
    order.append(m)
v('K4D9F.AxFinal')
open('order_full.txt','w').write('\n'.join(order)+'\n'); print(len(order))
from collections import Counter; print(Counter(m.split('.')[0] for m in order).most_common(40))
