from collections import Counter
from itertools import product
from pathlib import Path
import sys
def families(q):
    k=int(q[0]);assert k==4
    f=int(q[1],16);L=[0]*16
    for z in range(64):
        if f>>z&1:
            a,b,c=z&3,z>>2&3,z>>4&3
            d=1^a^b^c
            L[c+4*d]|=1<<a
    return tuple(sorted(set(L)-{0}))
def vals(m):
    return [i for i in range(4) if m>>i&1]
def tot(a,b):
    p=(0,2,1,3);q=(0,3,1,2)
    return len({p[x]^q[y] for x,y in product(vals(a),vals(b))})
def run(file):
    fam=Counter(families(l.split()) for l in Path(file).read_text().splitlines() if l.startswith('4 '))
    good=0
    for a,b in product(fam,repeat=2):
        if all(tot(x,y)==4 for x,y in product(a,b)):
            good+=fam[a]*fam[b]
    print('family signatures',len(fam),'root product cutoff',good,'of',sum(fam.values())**2)
if __name__=='__main__':run(sys.argv[1])
