#!/usr/bin/env python3
from itertools import permutations
from pathlib import Path
import sys
from audit_v import decode,transform

def mk(path):
    data=[int(l.split()[0],16) for l in Path(path).read_text().splitlines()]
    P=list(permutations(range(4)))
    def variants(a):
        return {sum(1<<transform(x,p) for x in decode(a)) for p in P}
    minima=[]; labeled=set(); bounds=[]
    for a in sorted(data,key=lambda x:(x.bit_count(),x)):
        witness=next((x for x in sorted(labeled) if x&a==x),None)
        if witness is None:
            minima.append(a);labeled|=variants(a);witness=a
        bounds.append((a,witness))
    def L(v):
        return '['+','.join(str(x) for x in v)+']'
    s='''import Std.Tactic

namespace VerticalTerminal

def labeled : List Nat := LABELED
def coverOK (p : Nat × Nat) : Bool := ((p.1 &&& p.2) == p.2) && labeled.contains p.2
def hitOK (a : Nat) : Bool := labeled.all (fun b => (a &&& b) != 0)
set_option maxRecDepth 4096
set_option maxHeartbeats 0
'''.replace('LABELED',L(sorted(labeled)))
    for i in range(0,len(bounds),12):
        pairs='['+','.join(f'({x},{y})' for x,y in bounds[i:i+12])+']'
        s+=f'theorem cover_{i//12:02} : ({pairs} : List (Nat × Nat)).all coverOK = true := by decide\n'
    for i,x in enumerate(minima):
        s+=f'theorem hit_{i:02} : hitOK {x} = true := by decide\n'
    s+='\nend VerticalTerminal\n'
    s+='\n#print axioms VerticalTerminal.cover_00\n#print axioms VerticalTerminal.hit_00\n'
    print(s)
    print('candidate',len(data),'minima',len(minima),'labeled minima',len(labeled),file=sys.stderr)
if __name__=='__main__':
    mk(sys.argv[1])
