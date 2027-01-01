import MathProofs.HasseJump.BagLeafReceipt
import MathProofs.HasseJump.BagLeafRecover

/-! # Backtracking for an arbitrary accepted leaf profile

The public lookup can prescribe the output bag, or select a complete
row. Each returns all three trees. The reader for hidden branches and
the padded tip reader are shared by the traversal.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n k i : ℕ} {G : Fin n → Fin n → Bool} {U A B C : Area n}
  {s t : Target n} {p : Receipt n} {L : Rows n} {T : Book n (Receipt n)}
  {H : Book n (GuideTree n)}

namespace Receipt

def tip (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (H : Book n (GuideTree n))
    (C : Area n) (i : ℕ) := mounted G U A H (start G U A k C i)

theorem tip_spec (sym : ∀ x y, G x y = G y x)
    (h : H.Records (hidden G U k) (Branch G U k)) :
    (tip G U A k H C i).Records (fixedRows G U A k (hidden G U k) (.tip C i))
      (Good G U A k (.tip C i)) :=
  mounted_spec sym h start_spec

def push (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (H : Book n (GuideTree n))
    (C : Area n) (i : ℕ) (pad T : Book n (Receipt n)) :=
  mounted G U A H (merge G U A k C i T pad)

theorem push_spec (sym : ∀ x y, G x y = G y x)
    (h : H.Records (hidden G U k) (Branch G U k))
    (l : T.Records L (Good G U A k (.fork C i s t))) :
    (push G U A k H C i (tip G U A k H ∅ 0) T).Records
      (pushRows G U A k (hidden G U k) C i L) (Good G U A k (.fork C i s t)) := by
  refine mounted_spec sym h (merge_spec sym l (tip_spec sym h) ?_)
  intro a b e f
  cases f
  exact .more e

def trace (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (H : Book n (GuideTree n)) :
    Target n → Book n (Receipt n)
  | .tip C i => tip G U A k H C i
  | .fork C i s t =>
    let l := trace G U A k H s
    let r := trace G U A k H t
    let base := mounted G U A H (merge G U A k C i l r)
    Book.run (push G U A k H C i (tip G U A k H ∅ 0)) base (3^U.card)

theorem trace_spec (sym : ∀ x y, G x y = G y x)
    (h : H.Records (hidden G U k) (Branch G U k)) (s : Target n) :
    (trace G U A k H s).Records (fullRows G U A k (hidden G U k) s) (Good G U A k s) := by
  induction s with
  | tip => exact tip_spec sym h
  | fork C i s t il ir =>
    rw [trace,fullRows]
    exact Book.Records.run (mounted_spec sym h (merge_spec sym il ir (fun a b => .fork a b)))
      (fun l => push_spec sym h l) _

end Receipt

def witnesses (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (s : Target n) :=
  Receipt.trace G U A k (branches G U k) s

theorem witnesses_spec (sym : ∀ x y, G x y = G y x) (s : Target n) :
    (witnesses G U A k s).Records (targetRows G U A k s) (Receipt.Good G U A k s) :=
  Receipt.trace_spec sym (branches_spec sym) s

def witnessAt (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (s : Target n) (B : Area n) :=
  let W := witnesses G U A k s
  if (B,U) ∈ W.keys then some (W.read (B,U)) else none

theorem witnessAt_iff (sym : ∀ x y, G x y = G y x) :
    (∃ p, witnessAt G U A k s B = some p) ↔ B ∈ roots G U A k s := by
  simp only [witnessAt,(witnesses_spec (U := U) (A := A) (k := k) sym s).1]
  have eq : B ∈ roots G U A k s ↔ (B,U) ∈ targetRows G U A k s := by
    constructor
    · intro m
      obtain ⟨⟨X,Y⟩,h,e⟩ := mem_image.mp m
      obtain ⟨hit,all⟩ := mem_filter.mp h
      exact (show (X,Y) = (B,U) from Prod.ext e all) ▸ hit
    exact fun m => mem_image.mpr ⟨(B,U),mem_filter.mpr ⟨m,rfl⟩,rfl⟩
  rw [eq]
  split <;> simp_all

def Realization (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (s : Target n)
    (p : Receipt n) : Prop :=
  Expansion s p.expanded ∧ Fits U A k p.expanded p.retained ∧
    Raises (actual A p.retained) s ∧ Grafts A k p.retained p.tree ∧
    p.tree.Linked ∧ p.tree.names = U ∧ p.tree.Covers G ∧ Small k p.tree

theorem Receipt.Good.finish (sym : ∀ x y, G x y = G y x) (h : Receipt.Good G U A k s (B,U) p) :
    Realization G U A k s p ∧ p.tree.bag = B := by
  have w := h.small
  obtain ⟨e,f,d,v,eq⟩ := h
  obtain ⟨bag,names⟩ := Prod.mk.inj eq
  exact ⟨⟨e,f,f.raises e,d,v.2.1,names.symm,v.covers sym,w⟩,bag.symm⟩

theorem witnessAt_some (sym : ∀ x y, G x y = G y x) (m : witnessAt G U A k s B = some p) :
    Realization G U A k s p ∧ p.tree.bag = B := by
  have spec := witnesses_spec (U := U) (A := A) (k := k) sym s
  simp only [witnessAt,spec.1] at m
  split at m
  · rename_i h
    cases m
    exact (spec.2 _ h).finish sym
  contradiction

def witness (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (s : Target n) :=
  let W := witnesses G U A k s
  (pickPair (W.keys.filter fun v => v.2 = U)).map W.read

theorem witness_some (sym : ∀ x y, G x y = G y x) (m : witness G U A k s = some p) :
    Realization G U A k s p := by
  obtain ⟨⟨B,V⟩,e,rfl⟩ := Option.map_eq_some_iff.mp m
  obtain ⟨h,eq⟩ := mem_filter.mp (pickPair_some e)
  change V = U at eq
  subst V
  have spec := witnesses_spec (U := U) (A := A) (k := k) sym s
  exact ((spec.2 (B,U) (spec.1 ▸ h)).finish sym).1

theorem witness_none (sym : ∀ x y, G x y = G y x) :
    witness G U A k s = none ↔ passes G U A k s = false := by
  simp only [witness,Option.map_eq_none_iff,pickPair_none,
    (witnesses_spec (U := U) (A := A) (k := k) sym s).1,passes,roots,
    decide_eq_false_iff_not,ne_eq,not_not,image_eq_empty,nonempty_iff_ne_empty]

end HasseJump.Frontier.Detour.Leaf
