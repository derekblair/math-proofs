#!/usr/bin/env python3
from importlib import import_module
from pathlib import Path
q=import_module('fixed-transfer')
S,T,v,end=q.table()
D=len(S)
rows=[[] for i in range(D)]
for src,r in enumerate(T):
    for dst,w in r: rows[dst].append((src,w))
print(Path(__file__).with_name('ObservableRecurrence.lean').read_text())
print("namespace FiniteTransferCertificate")
print("abbrev V := Fin 108 → ℤ")
print("def rows : Array (List (Fin 108 × ℤ)) := #[")
for row in rows:print("  "+(str(row) or "[]")+",")
print("]")
def vec(x):return "#["+",".join(map(str,x))+"]"
print("def initVec : Array ℤ := "+vec(v))
print("def suffixVec : Array ℤ := "+vec([e[2] for e in end]))
print(Path(__file__).with_name('transfer-kernel-tail.lean.txt').read_text())
