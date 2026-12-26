import MathProofs.ATSPCore.Locks

/-! Bounded reachability for the link and spanning tests. Each step
scans only vertices of a specified finite universe. -/
noncomputable section
namespace ATSPCore
open Finset
open scoped Classical
variable {α V I : Type}

def spread (U : Finset α) (edge : α → α → Prop) (X : Finset α) :=
  X ∪ U.filter fun v => ∃ u ∈ X, edge u v

def flood (U : Finset α) (seed : α → Prop) (edge : α → α → Prop) : ℕ → Finset α
  | 0 => U.filter seed
  | k+1 => spread U edge (flood U seed edge k)

def reach (U : Finset α) (seed : α → Prop) (edge : α → α → Prop) :=
  flood U seed edge U.card

variable {U : Finset α} {seed : α → Prop} {edge : α → α → Prop}
  {x y : α}

lemma flood_sub (k : ℕ) : flood U seed edge k ⊆ U := by
  induction k with
  | zero => exact filter_subset _ _
  | succ k ih => exact union_subset ih (filter_subset _ _)

lemma flood_fixed (U : Finset α) (seed : α → Prop) (edge : α → α → Prop) :
    spread U edge (reach U seed edge) = reach U seed edge := by
  have growth (k : ℕ) : flood U seed edge (k+1) = flood U seed edge k ∨
      k+1 ≤ (flood U seed edge (k+1)).card := by
    induction k with
    | zero =>
      by_cases he : flood U seed edge 1 = flood U seed edge 0
      · exact .inl he
      exact .inr (Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt
        (card_lt_card (ssubset_of_subset_of_ne subset_union_left (Ne.symm he)))))
    | succ k ih =>
      rcases ih with he|le
      · left
        exact congrArg (spread U edge) he
      by_cases he : flood U seed edge (k+1+1) = flood U seed edge (k+1)
      · exact .inl he
      exact .inr (le.trans_lt (card_lt_card
        (ssubset_of_subset_of_ne subset_union_left (Ne.symm he))))
  rcases growth U.card with h|h
  · exact h
  exact False.elim ((Nat.not_succ_le_self U.card) (h.trans (card_le_card (flood_sub _))))

lemma reach_start (hx : x ∈ U) (hs : seed x) : x ∈ reach U seed edge := by
  have all (k : ℕ) : x ∈ flood U seed edge k := by
    induction k with
    | zero => exact mem_filter.mpr ⟨hx,hs⟩
    | succ _ ih => exact mem_union_left _ ih
  exact all _

lemma reach_step (hx : x ∈ reach U seed edge) (hy : y ∈ U) (e : edge x y) :
    y ∈ reach U seed edge := by
  rw [← flood_fixed]
  exact mem_union_right _ (mem_filter.mpr ⟨hy,x,hx,e⟩)

lemma reach_induction (P : α → Prop) (hs : ∀ x ∈ U, seed x → P x)
    (he : ∀ u ∈ U, ∀ v ∈ U, P u → edge u v → P v) (hx : x ∈ reach U seed edge) : P x := by
  suffices h : ∀ k, ∀ v ∈ flood U seed edge k, P v from h _ _ hx
  intro k
  induction k with
  | zero =>
    intro v hv
    exact hs _ (mem_filter.mp hv).1 (mem_filter.mp hv).2
  | succ k ih =>
    intro v hv
    rcases mem_union.mp hv with a|a
    · exact ih _ a
    obtain ⟨m,u,hu,e⟩ := mem_filter.mp a
    exact he _ (flood_sub k hu) _ m (ih _ hu) e

def visible (P : Parts V) (m : V → Option I) (f : V → V) (B : Finset (V × V)) (i : I) :=
  reach P.R (fun v => ∃ u ∈ P.R, m u = some i ∧ (f u = v ∨ (f u,v) ∈ B))
    (fun a b => m a = none ∧ f a = b)

theorem visible_iff {P : Parts V} {m : V → Option I} {f : V → V}
    {B : Finset (V × V)} {i : I} {v : V} :
    v ∈ visible P m f B i ↔ Signal P m f B i v := by
  constructor
  · intro h
    apply reach_induction (Signal P m f B i) _ _ h
    · rintro y hy ⟨u,hu,e,a|a⟩
      · subst y
        exact .start hu e hy
      exact .jump hu e a hy
    rintro u _ y hy s ⟨e,rfl⟩
    exact .step s e hy
  intro h
  induction h with
  | @start u hr hi ha => exact reach_start ha ⟨u,hr,hi,.inl rfl⟩
  | @jump u t hr hi hp ht => exact reach_start ht ⟨u,hr,hi,.inr hp⟩
  | step _ e ha ih => exact reach_step ih ha ⟨e,rfl⟩

def adjacent (W : Finset (I × I)) (i j : I) := (i,j) ∈ W ∨ (j,i) ∈ W

def joins [Fintype I] (A : Finset I) (W : Finset (I × I)) :=
  ∀ i ∈ A, ∀ j ∈ A, j ∈ reach univ (fun k => i = k) (adjacent W)

theorem joins_iff [Fintype I] {A : Finset I} {W : Finset (I × I)} :
    joins A W ↔ Spans A W := by
  constructor
  · intro h P eq i hi j hj
    apply reach_induction (fun v => P i ↔ P v) _ _ (h i hi j hj)
    · rintro _ _ rfl
      exact Iff.rfl
    rintro u _ v _ e (a|a)
    · exact e.trans (eq (u,v) a)
    exact e.trans (eq (v,u) a).symm
  intro h i hi j hj
  let seen := fun v => v ∈ reach univ (fun k => i = k) (adjacent W)
  have eq (p) (hp : p ∈ W) : seen p.1 ↔ seen p.2 :=
    ⟨fun a => reach_step a (mem_univ _) (.inl hp),
     fun a => reach_step a (mem_univ _) (.inr hp)⟩
  exact (h seen eq i hi j hj).mp (reach_start (mem_univ _) rfl)

end ATSPCore
