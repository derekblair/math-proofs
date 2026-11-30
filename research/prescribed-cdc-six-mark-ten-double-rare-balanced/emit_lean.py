"""Render the rank-(d-1) affine witnesses as finite ordinary Lean instances."""
import json,sys
from pathlib import Path

def tr(t):
    return f'(tag {t[0]} {t[1]})' if isinstance(t[0],int) else f'(fork {tr(t[0])} {tr(t[1])})'

cases=json.load(open(sys.argv[1]))
print(Path(__file__).with_name('LeanHead').read_text())
tokens=[]
for i,(s,n,t,R) in enumerate(cases):
    print(f'-- {s} prescribed tagged stencil.')
    rows=', '.join('⟨['+', '.join(map(str,h))+f'], {d}, {b}⟩' for h,d,b in R)
    print(f'theorem stencil{i} : cover {tr(t)} {2*(n-1)} [{rows}] = true := by decide')
    tokens.append(f'stencil{i}')
for t in tokens:print('#print axioms',t)
print('end DoubleRareBlock')
