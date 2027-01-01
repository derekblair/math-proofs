import MathProofs.HasseJump.BagScan
import MathProofs.HasseJump.BagRows
import MathProofs.HasseJump.BagReportCheck

/-! # Checking arbitrary tapes without constructing a typed tree

Shape and index bounds give a typed tree even if no decomposition
exists with these bags. The remaining scans are interpreted on that
same tree. The measured width supplies all of its row length bounds.
-/

namespace HasseJump.Frontier.BagTree
open HasseTreedepth Param Finset Transfer.Traversal

variable {n : ℕ}

private theorem typeRow (b : List ℕ) (h : ∀ i ∈ b, i < n) :
    ∃ v : List (Fin n), b = v.map Fin.val := by
  induction b with
  | nil => exact ⟨[],rfl⟩
  | cons i b ih =>
    obtain ⟨hi,hb⟩ := List.forall_mem_cons.mp h
    obtain ⟨v,e⟩ := ih hb
    exact ⟨⟨i,hi⟩ :: v,congrArg (List.cons i) e⟩

private theorem typeTree (U : BagTree ℕ) (h : ∀ e ∈ write id U, ∀ i ∈ e.2, i < n) :
    ∃ T : BagTree (Fin n), write id U = write Fin.val T := by
  induction U with
  | tip b =>
    have row : ∀ i ∈ b, i < n := by
      intro i hi
      exact h (true,b.map id) (List.mem_singleton.mpr rfl) i (List.mem_map.mpr ⟨i,hi,rfl⟩)
    obtain ⟨v,hv⟩ := typeRow b row
    exact ⟨.tip v,by simp only [write,List.map_id,hv]⟩
  | fork b l r il ir =>
    have row : ∀ i ∈ b, i < n := by
      intro i hi
      exact h (false,b.map id) ((mem_fork id).mpr (.inr rfl)) i (List.mem_map.mpr ⟨i,hi,rfl⟩)
    obtain ⟨v,hv⟩ := typeRow b row
    obtain ⟨L,hl⟩ := il fun e m => h e ((mem_fork id).mpr (.inl (.inl m)))
    obtain ⟨R,hr⟩ := ir fun e m => h e ((mem_fork id).mpr (.inl (.inr m)))
    exact ⟨.fork v L R,by rw [write,write,hl,hr,List.map_id,hv]⟩

theorem shape_range_iff (n : ℕ) (w : Tape) :
    (shapeBit w && inRange n w) = true ↔ ∃ T : BagTree (Fin n), w = write Fin.val T := by
  rw [Bool.and_eq_true,shapeBit_iff,inRange_iff]
  constructor
  · rintro ⟨⟨U,rfl⟩,bounded⟩
    exact typeTree U bounded
  · rintro ⟨T,rfl⟩
    refine ⟨⟨number Fin.val T,(read_iff _ _).mp (read_write Fin.val T)⟩,?_⟩
    intro e m i hi
    obtain ⟨p,eq⟩ := record_at Fin.val m
    rw [eq] at hi
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    exact x.isLt

variable (P : Poset)

def inspect (w : Tape) : Bool :=
  (shapeBit w && inRange P.code.N w) &&
    (cleanRows w && (allConnected P.code.N w && covered P w))

theorem inspect_iff (w : Tape) :
    inspect P w = true ↔ ∃ T : BagTree (Fin P.code.N), w = write Fin.val T ∧
      Valid (HasseAdj P.code.rel) T (width w) := by
  rw [inspect,Bool.and_eq_true,shape_range_iff]
  constructor
  · rintro ⟨⟨T,rfl⟩,h⟩
    rw [Bool.and_eq_true,Bool.and_eq_true,cleanRows_iff,allConnected_iff,covered_iff] at h
    refine ⟨T,rfl,⟨h.1,fun x _ _ => mem_univ x,fun x _ => h.2.1 x,
      fun x _ y _ => h.2.2 x y⟩,?_⟩
    exact (width_le Fin.val T _).mp le_rfl
  · rintro ⟨T,rfl,h⟩
    refine ⟨⟨T,rfl⟩,?_⟩
    rw [Bool.and_eq_true,Bool.and_eq_true,cleanRows_iff,allConnected_iff,covered_iff]
    exact ⟨h.full.distinct,fun x => h.full.home x (mem_univ x),
      fun x y => h.full.edge x (mem_univ x) y (mem_univ y)⟩

/-- Numerical implementation of the old exact-field check. -/
def inspectWidth (k : ℕ) (w : Tape) : Bool := decide (width w = k) && inspect P w

theorem inspectWidth_eq (k : ℕ) (w : Tape) : inspectWidth P k w = bagsBit P k w := by
  apply Bool.eq_iff_iff.mpr
  rw [inspectWidth,Bool.and_eq_true,decide_eq_true_eq,inspect_iff,bagsBit_iff]
  exact ⟨fun ⟨eq,h⟩ => ⟨eq,eq ▸ h⟩,fun ⟨eq,h⟩ => ⟨eq,eq.symm ▸ h⟩⟩

end HasseJump.Frontier.BagTree
