import json
from pathlib import Path
X=json.load(open('../matrix90.json'))
def arr(xs,fmt=str):return '#['+','.join(fmt(x) for x in xs)+']'
def mat(xs,fmt=str):return '#[\n'+',\n'.join(arr(x,fmt) for x in xs)+'\n]'
def save(n,s):Path(n+'.lean').write_text(s+'\n')
def heads(names):return ''.join('import '+n+'\n' for n in names)+'namespace Stencil90\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
def chunks(tag, items, ty, fmt, size, default, imp):
 names=[]
 for k in range(0,len(items),size):
  n=f'{tag}Part{k//size:03}';names.append(n)
  save(n,heads(imp)+f'def {n}Data : Array ({ty}) := #[\n'+',\n'.join(fmt(x) for x in items[k:k+size])+'\n]\nend Stencil90')
 s=heads(names)+f'def {tag}Lookup (i : ℕ) : {ty} :=\n match i / {size} with\n'
 for k,n in enumerate(names):s+=f' | {k} => {n}Data.getD (i % {size}) ({default})\n'
 s+=f' | _ => {default}\nend Stencil90'
 save(tag+'Lookup',s)
 return tag+'Lookup',names
imp=['GramResidualInt','FourBlockCollision']
core=[]; data=[]
for tag,rows,ty in [('W90',X['W'],'ℤ'),('Q90',X['Q'],'ℤ'),('U90',X['U'],'ℤ'),('Idx90',X['idx'],'Fin 1291'),('Diff90',X['diffs'],'ℤ')]:
 a,b=chunks(tag,rows,'Array ('+ty+')',arr,5 if tag!='Diff90' else 25,'#[]',imp)
 core.append(a);data+=b
def prs(xs):return '['+','.join(f'({a},{b})' for a,b in xs)+']'
def opt(w):return 'none' if w is None else f'some (({w[0][0]},{w[0][1]}),({w[1][0]},{w[1][1]}))'
a,b=chunks('Member90',X['members'],'List (Fin 90×Fin 90)',prs,25,'[]',imp);data+=b
c,d=chunks('Witness90',X['witness'],'Option ((Fin 5×Fin 5)×(Fin 5×Fin 5))',opt,50,'none',imp);data+=d
save('Matrix90Core',heads(core[:3])+f'''open scoped BigOperators
open Finset StencilPSD
def W (i : Fin 90) (v : Fin 5) : ℤ := (W90Lookup i.val).getD v.val 0
def q : Matrix (Fin 90) (Fin 90) ℤ := fun i j=>(Q90Lookup i.val).getD j.val 0
def U (i j : Fin 90) : ℤ := (U90Lookup i.val).getD j.val 0
def scale : ℤ := {X['scale']}
def delta : ℤ := {X['delta']}
def c : ℤ := {X['c']}
def Q : Matrix (Fin 90) (Fin 90) ℝ := fun i j=>(q i j:ℝ)
end Stencil90''')
save('Matrix90DiffData',heads(['Matrix90Core']+core[3:])+f'''def diff (d : Fin 1291) (v : Fin 5) : ℤ := (Diff90Lookup d.val).getD v.val 0
def g (p : Fin 90×Fin 90) : Fin 1291 := (Idx90Lookup p.1.val).getD p.2.val 0
def z : Fin 1291 := {X['zero']}
end Stencil90''')
save('Matrix90FibreData',heads(['Matrix90DiffData',a,c])+'''def members (d : Fin 1291) : List (Fin 90×Fin 90) := Member90Lookup d.val
def witness (d : Fin 1291) : Option ((Fin 5×Fin 5)×(Fin 5×Fin 5)) := Witness90Lookup d.val
def fibreFast (d : Fin 1291) : ℤ := ((members d).map (fun p=>q p.1 p.2)).sum
end Stencil90''')
Path('parts.list').write_text('\n'.join(data)+'\n')
Path('rest.list').write_text('\n'.join(core+[a,c,'Matrix90Core','Matrix90DiffData','Matrix90FibreData','Matrix90KeyDefs','Matrix90Row00','Matrix90Key000'])+'\n')
for f in Path('..').glob('Matrix90*.lean'):
 if not Path(f.name).exists():Path(f.name).write_text(f.read_text())
