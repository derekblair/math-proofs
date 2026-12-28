import MathProofs.HasseJump.ExpressionInflate
import MathProofs.HasseJump.ExpressionHasse

/-! # A shortest named expression from the order on profiles

For either interpretation of the Hasse graph the least palette is
unchanged. At every feasible palette the minimum node count increases
by exactly two per additional vertex.
-/

namespace HasseJump.Clique.Search.Profiles
open HasseTreedepth Param Slots.Syntax

variable {n m k : ℕ} {d : Bool} {G : Fin n → Fin n → Prop}
  {H : Fin m → Fin m → Prop} {q : Fin n → Fin m}

theorem admits_iff (surj : Function.Surjective q)
    (eq : ∀ x y, H (q x) (q y) ↔ G x y) :
    Admits d H k ↔ Admits d G k := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨_,(clone_spec q d surj h.1).1.presents h eq⟩
  · rintro ⟨s,h⟩
    obtain ⟨t,p,_⟩ := representatives surj eq h
    exact ⟨t,p⟩

theorem shortest (surj : Function.Surjective q)
    (eq : ∀ x y, H (q x) (q y) ↔ G x y)
    {t : Term (Fin m) (Fin k)} (p : t.Presents d H)
    (best : ∀ v : Term (Fin m) (Fin k), v.Presents d H → t.nodes ≤ v.nodes) :
    (clone q t).Presents d G ∧ (clone q t).nodes + 2*m = t.nodes + 2*n ∧
      ∀ s : Term (Fin n) (Fin k), s.Presents d G → (clone q t).nodes ≤ s.nodes := by
  obtain ⟨h,len⟩ := clone_spec q d surj p.1
  have good := h.presents p eq
  rw [full_card p.2.1,full_card good.2.1] at len
  refine ⟨good,len,fun s ps => ?_⟩
  obtain ⟨v,pv,le⟩ := representatives surj eq ps
  have := best v pv
  omega

def target (d : Bool) (p : Poset) : Fin p.code.N → Fin p.code.N → Prop :=
  bif d then Covers p.code.rel else und (Covers p.code.rel)

def width (d : Bool) (p : Poset) := bif d then directedWidth p else coverWidth p

def original (d : Bool) (p : Poset) := bif d then directedTape p else coverTape p

def discover (d : Bool) (p : Poset) := inflate p (original d (quotient p))

variable (d) (p : Poset)

theorem target_eq (x y : Fin p.code.N) :
    target d (quotient p) (project p x) (project p y) ↔ target d p x y := by
  cases d with
  | true => exact covers_iff p x y
  | false => exact or_congr (covers_iff p x y) (covers_iff p y x)

theorem original_spec :
    width d p ≤ p.code.N+1 ∧ (∀ j, Admits d (target d p) j ↔ width d p ≤ j) ∧
    ∃ t : Term (Fin p.code.N) (Fin (width d p)), t.Presents d (target d p) ∧
      original d p = source t ∧ (named t).length ≤ horizon p.code.N ∧
      ∀ s : Term (Fin p.code.N) (Fin (width d p)), s.Presents d (target d p) →
        t.nodes ≤ s.nodes := by
  cases d with
  | true => exact directed_spec p
  | false => exact cover_spec p

theorem width_eq : width d (quotient p) = width d p := by
  have eq (j : ℕ) : width d (quotient p) ≤ j ↔ width d p ≤ j :=
    ((original_spec d (quotient p)).2.1 j).symm.trans
      ((admits_iff (d := d) (onto p) (target_eq d p)).trans ((original_spec d p).2.1 j))
  exact Nat.le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

theorem discover_spec :
    ∃ t : Term (Fin p.code.N) (Fin (width d p)), t.Presents d (target d p) ∧
      discover d p = source t ∧ (named t).length + 2*(quotient p).code.N =
        (original d (quotient p)).2.2.length + 2*p.code.N ∧
      ∀ s : Term (Fin p.code.N) (Fin (width d p)), s.Presents d (target d p) →
        t.nodes ≤ s.nodes := by
  have spec := (original_spec d (quotient p)).2.2
  rw [width_eq] at spec
  obtain ⟨t,h,e,_,best⟩ := spec
  obtain ⟨good,len,short⟩ := shortest (onto p) (target_eq d p) h best
  refine ⟨_,good,?_,?_,short⟩
  · rw [discover,e,inflate_eq]
  · rw [e]
    simpa only [source,named,encode_length] using len

theorem width_le : width d p ≤ (quotient p).code.N + 1 :=
  (width_eq d p).symm.le.trans (original_spec d (quotient p)).1

end HasseJump.Clique.Search.Profiles
