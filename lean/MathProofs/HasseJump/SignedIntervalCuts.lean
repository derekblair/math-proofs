import MathProofs.HasseJump.SignedIntervalProfiles
import MathProofs.HasseJump.CliqueBagWidth

/-! # Applying a second profile to read the new Hasse contacts

Each class on a child cut receives a single parent colour. This is the
only compatibility between cuts needed for the bag construction.
-/

namespace HasseJump.Clique.Active.Interval
open HasseTreedepth Param CountProgram
open Targets (Source)

private theorem factors {V K : Type} (A : Finset V) (p q : V → K)
    (h : ∀ a ∈ A, ∀ b ∈ A, p a = p b → q a = q b) :
    ∃ f : K → K, ∀ a ∈ A, q a = f (p a) := by
  classical
  refine ⟨fun i => if s : ∃ a ∈ A, p a = i then q s.choose else i,fun a ha => ?_⟩
  have s : ∃ b ∈ A, p b = p a := ⟨a,ha,rfl⟩
  dsimp only
  rw [dite_eq_left s]
  exact h a ha s.choose s.choose_spec.1 s.choose_spec.2.symm

variable (x : Source) {K : Type} [DecidableEq K]
  (t : Term (Fin x.1.code.N) K)

private local instance thin_dec :
    DecidableRel (α := Fin x.1.code.N) (β := Fin x.1.code.N) (thin x).code.rel :=
  fun a b => inferInstanceAs (Decidable (keep x a.val b.val = true))

private local instance profile_dec : DecidableEq (Dag.Profile (Mark K)) :=
  letI : DecidableEq (Mark K) := inferInstance
  inferInstanceAs (DecidableEq (Mark K × Finset (Mark K) × Finset (Mark K)))

def cut : Term (Fin x.1.code.N) (Dag.Profile (Mark K)) :=
  recolor (fun i : K => (zeroMark i,∅,∅)) (Dag.profile (thin x).code.rel (marked x t)) t

theorem cut_verts : (cut x t).verts = t.verts := recolor_verts _ _ _

theorem cut_color {a : Fin x.1.code.N} (ha : a ∈ t.verts) :
    (cut x t).color a = Dag.profile (thin x).code.rel (marked x t) a :=
  recolor_at _ _ _ ha

theorem cut_twins (tw : t.Twins (Covers x.1.code.rel)) :
    (cut x t).Twins (HasseAdj (thin x).code.rel) := by
  have : IsStrictOrder (Fin x.1.code.N) (thin x).code.rel := (thin x).isPoset
  intro a ha b hb eq z hz
  rw [cut_verts] at ha hb hz
  rw [cut_color x t ha,cut_color x t hb] at eq
  rw [← marked_verts x t] at ha hb hz
  obtain ⟨forward,back⟩ := (Dag.outside (generator_path x) (marked_twins x t tw)
    ha hb eq hz).2
  exact ⟨or_congr forward back,or_congr back forward⟩

variable {u : Term (Fin x.1.code.N) K}

theorem marked_map (tw : t.Twins (Covers x.1.code.rel)) (sub : t.verts ⊆ u.verts)
    {f : K → K} (coarse : ∀ i ∈ t.verts, u.color i = f (t.color i)) :
    ∃ g : Mark K → Mark K,
      ∀ a ∈ (marked x t).verts, (marked x u).color a = g ((marked x t).color a) := by
  have : IsStrictOrder _ x.1.code.rel := x.1.isPoset
  apply factors (marked x t).verts (marked x t).color (marked x u).color
  intro a ha b hb eq
  rw [marked_verts] at ha hb
  rw [marked_color x t ha,marked_color x t hb] at eq
  have same := Dag.stable (Verifier.Weighted.cover_reach (lt := x.1.code.rel))
    tw sub coarse ha hb (congrArg Prod.fst eq)
  rw [marked_color x u (sub ha),marked_color x u (sub hb)]
  have rest := congrArg Prod.snd eq
  exact Prod.ext same rest

theorem cut_grow (tw : t.Twins (Covers x.1.code.rel)) (sub : t.verts ⊆ u.verts)
    {f : K → K} (coarse : ∀ i ∈ t.verts, u.color i = f (t.color i)) (d : ℕ) :
    Biclique.core d (cut x t) ⊆ Biclique.core d (cut x u) := by
  have : IsStrictOrder (Fin x.1.code.N) (thin x).code.rel := (thin x).isPoset
  obtain ⟨g,hg⟩ := marked_map x t tw sub coarse
  have inside : (marked x t).verts ⊆ (marked x u).verts := by
    rw [marked_verts,marked_verts]
    exact sub
  apply Biclique.grow d
  · rw [cut_verts,cut_verts]
    exact sub
  intro a ha b hb eq
  rw [cut_verts] at ha hb
  rw [cut_color x t ha,cut_color x t hb] at eq
  rw [cut_color x u (sub ha),cut_color x u (sub hb)]
  rw [← marked_verts x t] at ha hb
  exact Dag.stable (generator_path x) (marked_twins x t tw) inside hg ha hb eq

end HasseJump.Clique.Active.Interval
