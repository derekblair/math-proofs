import MathProofs.PrescribedCDC.ContactProof

/-!
# Terminal contact for the whole register

Contact is unconditional, including between two arbitrarily permuted
entries. Only the membership tests for products of thin entries remain.
-/

namespace MarkedTreeCut.FivePalette.Register
open Finset

theorem contact_relative {a b : Row} (ha : a ∈ rows) (hb : b ∈ rows) (e : Rename) :
    a.Pass (b.act e) := by
  rcases List.mem_cons.mp ha with rfl|ha'
  · rcases List.mem_cons.mp hb with rfl|hb'
    · rw [Row.act_leaf]
      exact (first_pair _).2
    · simpa only [Row.act_leaf,Equiv.apply_symm_apply] using (leaf_pass b hb' (e.symm 4)).move e
  rcases List.mem_cons.mp hb with rfl|hb'
  · rw [Row.act_leaf]
    exact (leaf_pass a ha' _).flip
  exact Packed.tail_contact ha' hb' e

theorem terminal {a b : Row} (ha : a ∈ orbit rows) (hb : b ∈ orbit rows) : a.Pass b := by
  obtain ⟨x,hx,e,rfl⟩ := mem_orbit.mp ha
  obtain ⟨y,hy,f,hf⟩ := mem_orbit.mp (orbit_closed hb e.symm)
  have rel := contact_relative hx hy f
  rw [hf] at rel
  have moved := rel.move e
  rwa [show (b.act e.symm).act e = b from b.act_inv e.symm] at moved

def JoinTest (a b : Row) : Prop :=
  a.points.card + b.points.card ≤ 256 → ¬a.Rich → ¬b.Rich → ¬Full a b →
    ∀ e : Rename, (a.join (b.act e)).points = univ ∨ Represents rows (a.join (b.act e))

instance (a b : Row) : Decidable (JoinTest a b) := by unfold JoinTest; infer_instance

def closure : Bool := decide
  ((∀ b ∈ rest, LeafJoins rows b) ∧ (∀ a ∈ rest, JoinTest a a) ∧ rest.Pairwise JoinTest)

theorem remaining_of_join {a b : Row} (ha : a ∈ rest) (hb : b ∈ rest)
    (h : JoinTest a b) : Remaining rows a b := fun le _ => ⟨fun _ => Packed.tail_contact ha hb,h le⟩

theorem residual_of_closure (h : closure = true) : residual = true := by
  have test : (∀ b ∈ rest, LeafJoins rows b) ∧ (∀ a ∈ rest, JoinTest a a) ∧
      rest.Pairwise JoinTest := of_decide_eq_true h
  apply decide_eq_true
  exact ⟨test.1,fun a ha => remaining_of_join ha ha (test.2.1 a ha),
    List.Pairwise.imp_of_mem (fun ha hb => remaining_of_join ha hb) test.2.2⟩

theorem accepted_of_closure (h : closure = true) : accepted = true :=
  accepted_of_residual (residual_of_closure h)

end MarkedTreeCut.FivePalette.Register
