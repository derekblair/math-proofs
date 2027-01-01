"""Isolate the 33 explicit layout checks and their two applications."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from eighty110 import saved
from endpoint103 import _read
from positive97 import definition


def source():
    start = _read('PocketCover110').split('/-!',1)[1]
    yield 'import MathProofs.Erdos151.RamseyApply110\n\n/-!' + start
    yield """namespace Erdos151.PocketCover110
open ActiveCuts.RowMasks ActiveCuts.RowMasks.Color103 Contact109
open Finset
open scoped Classical
set_option maxHeartbeats 800000000
set_option maxRecDepth 131072
set_option Elab.async false
"""
    items = ['⟨first,Contact110.left⟩','⟨second,Contact110.right⟩']
    for i,g in enumerate(saved()):
        yield definition(f'graph{i}', 'ℕ', g)
        yield f"""theorem pass{i} : spokeCheck 7 7 graph{i} = true := by
  apply spokeCheck_of_list
  decide +kernel
"""
        items.append(f'⟨graph{i},pass{i}⟩')
    yield 'def tables : List {g // spokeCheck 7 7 g = true} :=\n  ['+',\n   '.join(items)+']'
    yield """
set_option maxHeartbeats 1000000

def Numbered : Prop :=
  ∀ {V : Type} {G : SimpleGraph V} {S M P : Finset V},
    Cut G S M P → mass G S ≤ 160 →
      ∃ g ∈ tables.map Subtype.val, ∃ f, Layout G S g f

theorem through (h : Numbered) : Through80 := by
  intro V G S M P cut bound
  obtain ⟨g,m,f,r⟩ := h cut bound
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
  exact ⟨a.val,f,r,a.property⟩

theorem short (h : Numbered) : PocketContactTest 258 :=
  contact (through h) 258

end Erdos151.PocketCover110"""


if __name__ == '__main__':
    if not __debug__ or len(sys.argv)!=1:
        raise SystemExit('usage: python3 -IB cover110.py')
    print('\n'.join(source()))
