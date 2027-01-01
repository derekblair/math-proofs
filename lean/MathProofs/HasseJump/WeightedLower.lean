import MathProofs.HasseJump.WeightedBlocks
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators

/-! # A lower bound for the materialized table, even at zero weights

It holds before testing for closed root flags. No lower bound for
other algorithms or for a pruned root demand is implied.
-/

namespace HasseJump.Clique.Verifier.Weighted.Blocks
open Term Finset

variable {K A : Type} [DecidableEq K] [DecidableEq A]
  {xs : List (K × A)} {l r : Term (K × A) K}

private theorem vacant (i : K) (u : Bank A K) :
    load (.empty i) (start (K × A) K).1.2 = marks (.empty i) u := by
  funext d
  simp [load,marks,verts]

private theorem opening (all : ∀ x, x ∈ xs) (v : K × A) (u : Bank A K) :
    let flag := fun d => decide (u d v.1 = some v.2)
    load (.leaf v v.1) (single xs v v.1 (flag false) (flag true)).1.2 = marks (.leaf v v.1) u := by
  let flag := fun d => decide (u d v.1 = some v.2)
  have h : (single xs v v.1 (flag false) (flag true)).1.2 =
      save xs (.leaf v v.1) (marks (.leaf v v.1) u) := by
    unfold single
    apply congrArg (save xs (.leaf v v.1))
    funext d
    rw [show (if d then flag true else flag false) = flag d by cases d <;> rfl]
    ext x
    by_cases e : x = v
    · subst x
      by_cases h : u d v.1 = some v.2 <;> simp [flag,marks,verts,h]
    · by_cases h : flag d = true <;> simp [marks,verts,e,h]
  exact (congrArg (load (.leaf v v.1)) h).trans (read_marks all (by
    intro x hx
    have e : x = v := mem_singleton.mp hx
    rw [e,color]) u)

private theorem no_pairs (l r : Term (K × A) K) (a b : Bank (K × A) K) (d : Bool) :
    remaining l r a (crossing l r a b (fun _ _ => false))
      (crossing r l b a (fun _ _ => false)) d = load l a d := by
  cases d <;> simp [remaining,crossing]

private theorem union_marks (all : ∀ x, x ∈ xs)
    (labels : ∀ x ∈ (fork l r).verts, (fork l r).color x = x.1)
    (u : Bank A K) {a b : Bank (K × A) K}
    (ha : load l a = marks l u) (hb : load r b = marks r u) :
    load (fork l r) (keep xs l r a b (fun _ _ => false) (fun _ _ => false)) =
      marks (fork l r) u := by
  have eq : keep xs l r a b (fun _ _ => false) (fun _ _ => false) =
      save xs (fork l r) (marks (fork l r) u) := by
    unfold keep
    apply congrArg (save xs (fork l r))
    funext d
    rw [no_pairs,no_pairs,ha,hb]
    ext x
    simp only [marks,verts,mem_filter,mem_union]
    tauto
  rw [eq,read_marks all labels]

variable [Fintype K]

theorem realize_marks (all : ∀ x, x ∈ xs) (w : (K × A) × (K × A) → ℕ)
    (i : K) (u : Bank A K) (ys : List (K × A)) :
    ∃ z ∈ table xs w (line i ys), load (line i ys) z.1.2 = marks (line i ys) u := by
  letI : DecidableEq (Bank (K × A) K) := inferInstance
  induction ys with
  | nil => exact ⟨start (K × A) K,mem_singleton_self _,vacant i u⟩
  | cons v ys ih =>
    let l : Term (K × A) K := .leaf v v.1
    let r := line i ys
    let flag := fun d => decide (u d v.1 = some v.2)
    let a := single xs v v.1 (flag false) (flag true)
    have ma : a ∈ table xs w l := by
      change a ∈ table xs w (.leaf v v.1)
      rw [table]
      exact mem_image.mpr ⟨(flag false,flag true),mem_univ _,rfl⟩
    obtain ⟨b,mb,hb⟩ := ih
    let p : Panel K := fun _ _ => false
    have m : joinRow xs w l r a b p p ∈ candidates xs w l r (table xs w l) (table xs w r) :=
      mem_image.mpr ⟨((a,b),p,p),mem_product.mpr ⟨mem_product.mpr ⟨ma,mb⟩,mem_univ _⟩,rfl⟩
    obtain ⟨z,hz,e,_⟩ := prune_best m
    refine ⟨z,hz,?_⟩
    rw [e]
    exact union_marks (l := l) (r := r) all (colour i (v :: ys)) u (opening all v u) hb

theorem lower [Fintype A] (all : ∀ x, x ∈ xs) (w : (K × A) × (K × A) → ℕ) (i : K) :
    (Fintype.card A + 1)^(Fintype.card K * 2) ≤ (table xs w (line i xs)).card := by
  let t := line i xs
  let rows := table xs w t
  let f := fun z : Row (K × A) K => load t z.1.2
  have sub : (univ : Finset (Bank A K)).image (marks t) ⊆ rows.image f := by
    intro s hs
    obtain ⟨u,_,rfl⟩ := mem_image.mp hs
    obtain ⟨z,m,e⟩ := realize_marks all w i u xs
    exact mem_image.mpr ⟨z,m,e⟩
  have h := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ (distinct i all),card_univ] at h
  simpa only [Bank,Fintype.card_fun,Fintype.card_option,Fintype.card_bool,← pow_mul] using h

end HasseJump.Clique.Verifier.Weighted.Blocks
