from pathlib import Path
import json
X=json.load(open('matrix90.json'))
def arr(xs,fmt=str):return '#['+','.join(fmt(x) for x in xs)+']'
def arrmat(xs):return '#[\n'+',\n'.join(arr(x) for x in xs)+'\n]'
def save(name,s):Path(name+'.lean').write_text(s+'\n')
header='import GramResidualInt\nimport FourBlockCollision\nopen scoped BigOperators\nopen Finset StencilPSD\nnamespace Stencil90\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
s=header
s+=f'def WData : Array (Array ℤ) := {arrmat(X["W"])}\ndef W (i : Fin 90) (v : Fin 5) : ℤ := (WData.getD i.val #[]).getD v.val 0\n'
s+=f'def QData : Array (Array ℤ) := {arrmat(X["Q"])}\ndef q : Matrix (Fin 90) (Fin 90) ℤ := fun i j=>(QData.getD i.val #[]).getD j.val 0\n'
s+=f'def UData : Array (Array ℤ) := {arrmat(X["U"])}\ndef U (i j : Fin 90) : ℤ := (UData.getD i.val #[]).getD j.val 0\n'
s+='\n'.join(f'def {x} : ℤ := {X[x]}'for x in ['scale','delta','c'])+'\n'
s+='def Q : Matrix (Fin 90) (Fin 90) ℝ := fun i j=>(q i j:ℝ)\nend Stencil90'
save('Matrix90Core',s)
s='import Matrix90Core\nnamespace Stencil90\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
s+=f'def diffData : Array (Array ℤ) := {arrmat(X["diffs"])}\ndef diff (d : Fin 1291) (v : Fin 5) : ℤ := (diffData.getD d.val #[]).getD v.val 0\n'
s+=f'def idxData : Array (Array (Fin 1291)) := {arrmat(X["idx"])}\ndef g (p : Fin 90×Fin 90) : Fin 1291 := (idxData.getD p.1.val #[]).getD p.2.val 0\ndef z : Fin 1291 := {X["zero"]}\nend Stencil90'
save('Matrix90DiffData',s)
def prs(xs):return '['+','.join(f'({a},{b})' for a,b in xs)+']'
def opt(w):return 'none' if w is None else f'some (({w[0][0]},{w[0][1]}),({w[1][0]},{w[1][1]}))'
s='import Matrix90DiffData\nnamespace Stencil90\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
s+='def memberData : Array (List (Fin 90×Fin 90)) := #[\n'+',\n'.join(prs(x) for x in X['members'])+'\n]\n'
s+='def members (d : Fin 1291) : List (Fin 90×Fin 90) := memberData.getD d.val []\n'
s+='def witnessData : Array (Option ((Fin 5×Fin 5)×(Fin 5×Fin 5))) := '+arr(X['witness'],opt)+'\n'
s+='def witness (d : Fin 1291) : Option ((Fin 5×Fin 5)×(Fin 5×Fin 5)) := witnessData.getD d.val none\n'
s+='def fibreFast (d : Fin 1291) : ℤ := ((members d).map (fun p=>q p.1 p.2)).sum\nend Stencil90'
save('Matrix90FibreData',s)
for i in range(90):
 s=f'''import Matrix90FibreData
open scoped BigOperators
open Finset StencilPSD
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem rowResidual{i:02} : ∀ j : Fin 90,|scale*q {i} j-(∑ b : Fin 90,U {i} b*U j b)-(if ({i}:Fin 90)=j then delta else 0)|≤c := by decide
theorem rowSym{i:02} : ∀ j : Fin 90,q {i} j=q j {i} := by decide
theorem rowDiff{i:02} : ∀ (j : Fin 90) (v : Fin 5),diff (g ({i},j)) v=W {i} v-W j v := by decide
theorem rowCoverage{i:02} : ∀ j : Fin 90,({i},j)∈members (g ({i},j)) := by decide
#print axioms rowResidual{i:02}
#print axioms rowSym{i:02}
#print axioms rowDiff{i:02}
#print axioms rowCoverage{i:02}
end Stencil90'''
 save(f'Matrix90Row{i:02}',s)
s='''import Matrix90FibreData
open StencilPSD
namespace Stencil90
def witnessOK (d : Fin 1291) : Prop := match witness d with
  | none=>fibreFast d=0
  | some (p,q)=>∀ v : Fin 5,diff d v=deltaDigit p q v
instance (d : Fin 1291) : Decidable (witnessOK d) := by unfold witnessOK;split <;> infer_instance
def uniqueOK (d : Fin 1291) : Prop := (∀ v : Fin 5,diff d v=0)→d=z
instance (d : Fin 1291) : Decidable (uniqueOK d) := by unfold uniqueOK;infer_instance
def keyCheck (d : Fin 1291) : Bool :=
  (members d).all (fun p=>decide (g p=d)) && decide ((members d).Nodup ∧ witnessOK d ∧ uniqueOK d)
end Stencil90'''
save('Matrix90KeyDefs',s)
for i in range(130):
 keys=list(range(i*10,min((i+1)*10,1291)))
 s=f'''import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk{i:03} : List (Fin 1291) := {str(keys)}
theorem keyChunk{i:03}_pass : keyChunk{i:03}.all keyCheck=true := by decide
#print axioms keyChunk{i:03}_pass
end Stencil90'''
 save(f'Matrix90Key{i:03}',s)
