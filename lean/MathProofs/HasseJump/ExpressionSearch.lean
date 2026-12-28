import MathProofs.HasseJump.ExpressionComplete
import MathProofs.HasseJump.ExpressionCap

/-! # Deciding a palette bound and synthesizing a shortest named term -/

namespace HasseJump.Clique.Search
open Term Slots.Syntax

variable {n k : ℕ} {d : Bool} {G : Fin n → Fin n → Prop} [DecidableRel G]
  {t : Term (Fin n) (Fin k)}

def finalBit (d : Bool) (G : Fin n → Fin n → Prop) [DecidableRel G]
    (t : Term (Fin n) (Fin k)) :=
  decide (∀ x, x ∈ t.verts) && fitsBit d G (fun _ => false) t

theorem final_iff : finalBit d G t = true ↔ t.Presents d G := by
  rw [finalBit,Bool.and_eq_true,decide_eq_true_eq,fitsBit_iff]
  constructor
  · rintro ⟨full,h⟩
    refine ⟨h.valid,full,fun x y => ?_⟩
    simpa using (h.arcs x (full x) y (full y)).symm
  · intro h
    exact ⟨h.2.1,h.1,fun x _ y _ => by simp [h.2.2]⟩

def search (d : Bool) (G : Fin n → Fin n → Prop) [DecidableRel G] (k : ℕ) :=
  best ((bank d G (List.finRange n) (List.finRange k) (horizon n)).filter (finalBit d G))

theorem found (h : search d G k = some t) :
    t.Presents d G ∧ t.nodes ≤ horizon n := by
  obtain ⟨m,p⟩ := List.mem_filter.mp (best_some h).1
  exact ⟨final_iff.mp p,by simpa using (bank_entry m).1⟩

theorem attain (h : t.Presents d G) :
    ∃ u, search d G k = some u ∧ u.nodes ≤ t.nodes := by
  have all : ∀ x, x ∈ List.finRange n := by simp
  have labels : ∀ i, i ∈ List.finRange k := by simp
  have a : Fits d G (fun _ => false) t :=
    ⟨h.1,fun x _ y _ => by simp [h.2.2]⟩
  obtain ⟨v,m,s,ok,le⟩ := complete all labels a
  rw [List.length_finRange] at m
  have p : finalBit d G v = true := by
    rw [finalBit,Bool.and_eq_true,decide_eq_true_eq,fitsBit_iff,s.support]
    exact ⟨h.2.1,ok⟩
  have hit : v ∈ (bank d G (List.finRange n) (List.finRange k) (horizon n)).filter
      (finalBit d G) := List.mem_filter.mpr ⟨m,p⟩
  obtain ⟨u,e,hu⟩ := best_le hit
  exact ⟨u,e,hu.trans le⟩

theorem search_spec (e : search d G k = some t) :
    t.Presents d G ∧ (named t).length ≤ horizon n ∧
      ∀ u : Term (Fin n) (Fin k), u.Presents d G → t.nodes ≤ u.nodes := by
  obtain ⟨p,h⟩ := found e
  refine ⟨p,by rw [named,encode_length]; exact h,?_⟩
  intro u hu
  obtain ⟨v,eq,le⟩ := attain hu
  have same := Option.some.inj (eq.symm.trans e)
  subst v
  exact le

def Admits (d : Bool) (G : Fin n → Fin n → Prop) (k : ℕ) :=
  ∃ t : Term (Fin n) (Fin k), t.Presents d G

theorem search_none : search d G k = none ↔ ¬ Admits d G k := by
  constructor
  · rintro no ⟨t,h⟩
    obtain ⟨u,e,_⟩ := attain h
    rw [no] at e
    contradiction
  · intro no
    cases e : search d G k with
    | none => rfl
    | some t => exact (no ⟨t,(found e).1⟩).elim

omit [DecidableRel G] in
/-- A successful test is preserved under injective renaming. -/
theorem Admits.mono {j : ℕ} (h : Admits d G k) (le : k ≤ j) : Admits d G j := by
  obtain ⟨t,p⟩ := h
  let c : Fin k → Fin j := fun i => ⟨i.val,i.isLt.trans_le le⟩
  have inj : Function.Injective c := fun _ _ e => Fin.ext (congrArg (@Fin.val j) e)
  refine ⟨Compiler.number c t,Compiler.number_valid inj p.1,?_,?_⟩
  · rw [Compiler.number_verts]
    exact p.2.1
  · exact fun x y => (number_edge_iff inj d t x y).trans (p.2.2 x y)

end HasseJump.Clique.Search
