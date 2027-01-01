import MathProofs.HasseJump.BagLeafCertified

/-! # Exact width trials from any covering guide

Try the local decompositions first. If they fail, look for a certified
local obstruction before using the whole vertex set. The map builder
is only a search heuristic. Its choices are checked before use, and
the general decision theorem is independent of their quality.
-/

namespace HasseJump.Frontier.Detour.Leaf.Improve
open Finset Guide Direction

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {d g : GuideTree n}
  {maps : Area n → Fin n → Fin n}

/-- Absorb one outside component into a contact covering the largest
number of still missing incident edges. Unused components stay put. -/
def assign (H F : Fin n → Fin n → Bool) (U : Area n)
    (state : (Fin n → Fin n) × Finset (Fin n × Fin n)) (C : Area n) :=
  let N := U.filter fun a => ∃ x ∈ C, H a x = true
  let hits := fun a => N.filter fun b => F a b = true ∧ (a,b) ∉ state.2
  let best := N.filter fun a => (hits a).Nonempty ∧ ∀ b ∈ N, (hits b).card ≤ (hits a).card
  if h : best.Nonempty then
    let a := best.min' h
    let E := hits a
    (fun x => if x ∈ C then a else state.1 x,
      state.2 ∪ (E.image (Prod.mk a) ∪ E.image fun b => (b,a)))
  else state

def propose (H F : Fin n → Fin n → Bool) (U : Area n) :=
  let old := (univ : Finset (Fin n × Fin n)).filter fun v => H v.1 v.2 = true
  ((parts H univ U).foldl (assign H F U) (id,old)).1

def adaptive (G : Fin n → Fin n → Bool) (k : ℕ) (d : GuideTree n)
    (maps : Area n → Fin n → Fin n) :=
  match stitchGuide G k d with
  | some t => some t
  | none => if obstruction G k d maps then none else smallRoot G univ ∅ k

theorem adaptive_some (sym : ∀ x y, G x y = G y x)
    (link : d.Linked) (all : d.names = univ) (edges : d.Covers G)
    (h : adaptive G k d maps = some g) :
    g.Linked ∧ g.names = univ ∧ g.Covers G ∧ Small k g ∧ forks g ≤ n + 2 * forks d := by
  unfold adaptive at h
  cases e : stitchGuide G k d with
  | some t =>
    rw [e] at h
    cases h
    obtain ⟨l,a,_,c,s⟩ := stitchGuide_some sym link edges e
    have size := stitchGuide_forks sym link e
    rw [all,card_univ,Fintype.card_fin] at size
    exact ⟨l,a.trans all,c,s,size⟩
  | none =>
    rw [e] at h
    change (if obstruction G k d maps then none else smallRoot G univ ∅ k) = some g at h
    split at h
    · contradiction
    obtain ⟨⟨l,a,c,s,_⟩,bound⟩ := smallRoot_result sym h
    have le := bound.trans ((card_le_univ _).trans_eq (Fintype.card_fin n))
    exact ⟨l,a,c,s,le.trans (Nat.le_add_right _ _)⟩

theorem adaptive_iff (sym : ∀ x y, G x y = G y x)
    (link : d.Linked) (all : d.names = univ) (edges : d.Covers G) :
    (∃ g, adaptive G k d maps = some g) ↔ TreewidthLE (fun x y => G x y = true) k := by
  constructor
  · rintro ⟨t,m⟩
    obtain ⟨l,a,c,s,_⟩ := adaptive_some sym link all edges m
    obtain ⟨T,_⟩ := GuideTree.decomposition (R := fun x y => G x y = true)
      (fun _ _ e => e) l a c s
    exact ⟨T⟩
  intro width
  unfold adaptive
  cases e : stitchGuide G k d with
  | some t => exact ⟨t,rfl⟩
  | none =>
    have no : ¬ obstruction G k d maps = true := fun h => obstruction_sound sym h width
    obtain ⟨t,l,a,c,s⟩ := Select.Fatness.from_treewidth (G := G) (fun _ _ e => e) width
    simpa only [ite_eq_right no] using smallRoot_exists sym l a c s (empty_subset _)

theorem adaptive_local (sym : ∀ x y, G x y = G y x) (pass : checkAt G k d maps = true) :
    adaptive G k d maps = stitchGuide G k d := by
  unfold adaptive
  cases e : stitchGuide G k d with
  | some => rfl
  | none => simp [obstruction_of_checked sym pass e]

/-- Use a single bag on guide failure. A failed guide rules out a
layout promise, but alone cannot reject a width trial. -/
def chooseGuide (G : Fin n → Fin n → Bool) (t p : ℕ) :=
  (guide G t (p+1)).getD (.tip univ)

theorem chooseGuide_spec (sym : ∀ x y, G x y = G y x) (t p : ℕ) :
    let d := chooseGuide G t p
    d.Linked ∧ d.names = univ ∧ d.Covers G := by
  have h := guide_spec (t := t) sym (Nat.succ_pos p)
  unfold chooseGuide
  cases e : guide G t (p+1) with
  | none => exact ⟨trivial,rfl,fun _ i _ j _ => ⟨_,mem_singleton_self _,i,j⟩⟩
  | some d =>
    rw [e] at h
    exact ⟨h.1.2.2.1,h.2,h.1.2.1⟩

def search (G : Fin n → Fin n → Bool) (k t p : ℕ) :=
  let d := chooseGuide G t p
  adaptive G k d (propose (improve G k) (fillAdhesions G d))

theorem search_iff (sym : ∀ x y, G x y = G y x) (t p : ℕ) :
    (∃ g, search G k t p = some g) ↔ TreewidthLE (fun x y => G x y = true) k := by
  obtain ⟨l,a,c⟩ := chooseGuide_spec sym t p
  exact adaptive_iff sym l a c

theorem search_some (sym : ∀ x y, G x y = G y x) {t p : ℕ} (h : search G k t p = some g) :
    g.Linked ∧ g.names = univ ∧ g.Covers G ∧ Small k g ∧
      forks g ≤ n + 2 * forks (chooseGuide G t p) := by
  obtain ⟨l,a,c⟩ := chooseGuide_spec sym t p
  exact adaptive_some sym l a c h

end HasseJump.Frontier.Detour.Leaf.Improve
