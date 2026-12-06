#!/usr/bin/env python3
from itertools import product
from pathlib import Path
import runpy

C=runpy.run_path(str(Path(__file__).with_name('J-J-TWO-RICH-SCALAR.py')))
form,point,R,T=[C[x] for x in ['form','point','R','T']]

def menu(a,b):
    return {(form(R[u]^T[R[x]],3),form(R[v]^T[R[y]],2))
         for (u,v),(x,y) in product(point(a),point(b))}

def main():
    tx=[a for a,s in C['closer']() if s==7]
    assert len(tx)==68
    ans={(0,0),(0,1),(1,0),(1,1)}
    assert all(menu(a,b)==ans for a,b in product(tx,repeat=2))
    compact=menu(12,4352)
    assert compact=={(1,1)}
    print("PASS literal 68-by-68 exact projection states, complete directional menus",len(tx)**2)
    print('projection-only negative control',12,4352,sorted(compact))

if __name__=='__main__':main()
