import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Non-backtracking walks in finite two-regular structures

Let `adj` be a symmetric irreflexive relation on a type `α` and `S` a finite set in which every
element has exactly two `adj`-neighbours (`TwoRegularOn adj S`). Starting from two adjacent
elements `s₀, s₁` of `S`, the non-backtracking walk `f` (`f (i + 2)` is the neighbour of
`f (i + 1)` other than `f i`) runs around a cycle: `exists_cycle` gives a period `L ≥ 3` with
`f i = f j ↔ i % L = j % L`.

This is the only fact about cycle components of two-regular graphs that the radius-three proof
of `RadiusThree` uses; it is applied there three times (to the vertices of the third layer with
two neighbours in that layer, to the "dual" graph on paired third-layer vertices, and to the
second layer once the third is empty).
-/

namespace MathProofs.ErdosGyarfas.DiameterFour

section TwoRegular

variable {α : Type*}

/-- Every element of `S` has exactly two distinct `adj`-neighbours in `S`. -/
def TwoRegularOn (adj : α → α → Prop) (S : Finset α) : Prop :=
  ∀ s ∈ S, ∃ a b, a ≠ b ∧ a ∈ S ∧ b ∈ S ∧ adj s a ∧ adj s b ∧
    ∀ x ∈ S, adj s x → x = a ∨ x = b

variable (adj : α → α → Prop) (S : Finset α)

open Classical in
/-- The `S`-neighbour of `b` other than `a` (junk value `a` if there is no such unique one). -/
noncomputable def other (a b : α) : α :=
  if h : ∃ c, c ∈ S ∧ adj b c ∧ c ≠ a ∧ ∀ x ∈ S, adj b x → x = a ∨ x = c then h.choose else a

variable {adj S}

theorem other_eq (h2 : TwoRegularOn adj S) {a b c : α} (hb : b ∈ S) (ha : a ∈ S)
    (hba : adj b a) (hc : c ∈ S) (hbc : adj b c) (hca : c ≠ a) : other adj S a b = c := by
  obtain ⟨p, q, hpq, hp, hq, hbp, hbq, hall⟩ := h2 b hb
  have key : ∀ x ∈ S, adj b x → x = a ∨ x = c := by
    intro x hx hbx
    rcases hall x hx hbx with rfl | rfl <;> rcases hall a ha hba with h1 | h1 <;>
      rcases hall c hc hbc with h3 | h3 <;> grind
  have hex : ∃ c, c ∈ S ∧ adj b c ∧ c ≠ a ∧ ∀ x ∈ S, adj b x → x = a ∨ x = c :=
    ⟨c, hc, hbc, hca, key⟩
  unfold other
  rw [dite_eq_left hex]
  obtain ⟨h1, h2', h3, _⟩ := hex.choose_spec
  rcases key _ h1 h2' with h | h
  · exact absurd h h3
  · exact h

/-- The neighbour pairs `(f n, f (n + 1))` of the non-backtracking walk from `s₀, s₁`. -/
noncomputable def nbPair (adj : α → α → Prop) (S : Finset α) (s₀ s₁ : α) : ℕ → α × α
  | 0 => (s₀, s₁)
  | n + 1 => ((nbPair adj S s₀ s₁ n).2, other adj S (nbPair adj S s₀ s₁ n).1 (nbPair adj S s₀ s₁ n).2)

/-- The non-backtracking walk from `s₀, s₁`. -/
noncomputable def nbWalk (adj : α → α → Prop) (S : Finset α) (s₀ s₁ : α) (n : ℕ) : α :=
  (nbPair adj S s₀ s₁ n).1

theorem nbPair_snd (s₀ s₁ : α) (n : ℕ) :
    (nbPair adj S s₀ s₁ n).2 = nbWalk adj S s₀ s₁ (n + 1) := rfl

theorem nbPair_eq (s₀ s₁ : α) (n : ℕ) :
    nbPair adj S s₀ s₁ n = (nbWalk adj S s₀ s₁ n, nbWalk adj S s₀ s₁ (n + 1)) := rfl

theorem nbWalk_add_two (s₀ s₁ : α) (n : ℕ) :
    nbWalk adj S s₀ s₁ (n + 2) = other adj S (nbWalk adj S s₀ s₁ n) (nbWalk adj S s₀ s₁ (n + 1)) :=
  rfl

section Walk

variable (hsymm : ∀ a b, adj a b → adj b a) (h2 : TwoRegularOn adj S)
  {s₀ s₁ : α} (h0 : s₀ ∈ S) (h1 : s₁ ∈ S) (h01 : adj s₀ s₁)
include hsymm h2 h0 h1 h01

/-- The walk stays in `S`, consecutive elements are adjacent, it never backtracks, and the two
neighbours of `f (n + 1)` are `f n` and `f (n + 2)`. -/
theorem nbWalk_spec (n : ℕ) :
    nbWalk adj S s₀ s₁ n ∈ S ∧ nbWalk adj S s₀ s₁ (n + 1) ∈ S ∧
      adj (nbWalk adj S s₀ s₁ n) (nbWalk adj S s₀ s₁ (n + 1)) ∧
      nbWalk adj S s₀ s₁ (n + 2) ∈ S ∧
      adj (nbWalk adj S s₀ s₁ (n + 1)) (nbWalk adj S s₀ s₁ (n + 2)) ∧
      nbWalk adj S s₀ s₁ (n + 2) ≠ nbWalk adj S s₀ s₁ n ∧
      ∀ x ∈ S, adj (nbWalk adj S s₀ s₁ (n + 1)) x →
        x = nbWalk adj S s₀ s₁ n ∨ x = nbWalk adj S s₀ s₁ (n + 2) := by
  induction n with
  | zero =>
    have ha : nbWalk adj S s₀ s₁ 0 = s₀ := rfl
    have hb : nbWalk adj S s₀ s₁ 1 = s₁ := rfl
    obtain ⟨p, q, hpq, hp, hq, hbp, hbq, hall⟩ := h2 s₁ h1
    have hs0 := hall s₀ h0 (hsymm _ _ h01)
    -- the neighbour of `s₁` other than `s₀`
    obtain ⟨c, hc, hbc, hca, hcall⟩ : ∃ c, c ∈ S ∧ adj s₁ c ∧ c ≠ s₀ ∧
        ∀ x ∈ S, adj s₁ x → x = s₀ ∨ x = c := by
      rcases hs0 with rfl | rfl
      · exact ⟨q, hq, hbq, fun h => hpq h.symm, fun x hx hx' => by grind⟩
      · exact ⟨p, hp, hbp, hpq, fun x hx hx' => by grind⟩
    have hc2 : nbWalk adj S s₀ s₁ 2 = c := by
      rw [nbWalk_add_two, ha, hb]; exact other_eq h2 h1 h0 (hsymm _ _ h01) hc hbc hca
    simp only [zero_add, ha, hb, hc2]
    exact ⟨h0, h1, h01, hc, hbc, hca, hcall⟩
  | succ n ih =>
    obtain ⟨_, hb, _, hc, hbc, _, _⟩ := ih
    set a := nbWalk adj S s₀ s₁ (n + 1)
    set b := nbWalk adj S s₀ s₁ (n + 2)
    obtain ⟨p, q, hpq, hp, hq, hbp, hbq, hall⟩ := h2 b hc
    have hsa := hall a hb (hsymm _ _ hbc)
    obtain ⟨c, hc', hbc', hca, hcall⟩ : ∃ c, c ∈ S ∧ adj b c ∧ c ≠ a ∧
        ∀ x ∈ S, adj b x → x = a ∨ x = c := by
      rcases hsa with h | h
      · exact ⟨q, hq, hbq, fun e => hpq (h ▸ e.symm), fun x hx hx' => by grind⟩
      · exact ⟨p, hp, hbp, fun e => hpq (h ▸ e), fun x hx hx' => by grind⟩
    have hc3 : nbWalk adj S s₀ s₁ (n + 1 + 2) = c := by
      rw [nbWalk_add_two]; exact other_eq h2 hc hb (hsymm _ _ hbc) hc' hbc' hca
    refine ⟨hb, hc, hbc, ?_, ?_, ?_, ?_⟩ <;> rw [hc3]
    exacts [hc', hbc', hca, hcall]

theorem nbWalk_mem (n : ℕ) : nbWalk adj S s₀ s₁ n ∈ S :=
  (nbWalk_spec hsymm h2 h0 h1 h01 n).1

theorem nbWalk_adj (n : ℕ) : adj (nbWalk adj S s₀ s₁ n) (nbWalk adj S s₀ s₁ (n + 1)) :=
  (nbWalk_spec hsymm h2 h0 h1 h01 n).2.2.1

theorem nbWalk_ne (n : ℕ) : nbWalk adj S s₀ s₁ (n + 2) ≠ nbWalk adj S s₀ s₁ n :=
  (nbWalk_spec hsymm h2 h0 h1 h01 n).2.2.2.2.2.1

theorem nbWalk_nbrs (n : ℕ) : ∀ x ∈ S, adj (nbWalk adj S s₀ s₁ (n + 1)) x →
    x = nbWalk adj S s₀ s₁ n ∨ x = nbWalk adj S s₀ s₁ (n + 2) :=
  (nbWalk_spec hsymm h2 h0 h1 h01 n).2.2.2.2.2.2

/-- Reversibility: `f n` is determined by `f (n + 1)` and `f (n + 2)`. -/
theorem nbWalk_back (n : ℕ) :
    other adj S (nbWalk adj S s₀ s₁ (n + 2)) (nbWalk adj S s₀ s₁ (n + 1)) = nbWalk adj S s₀ s₁ n :=
  other_eq h2 (nbWalk_mem hsymm h2 h0 h1 h01 (n + 1)) (nbWalk_mem hsymm h2 h0 h1 h01 (n + 2))
    (nbWalk_adj hsymm h2 h0 h1 h01 (n + 1)) (nbWalk_mem hsymm h2 h0 h1 h01 n)
    (hsymm _ _ (nbWalk_adj hsymm h2 h0 h1 h01 n)) (nbWalk_ne hsymm h2 h0 h1 h01 n).symm

/-- The pair sequence is injective step by step. -/
theorem nbPair_inj {m n : ℕ} (h : nbPair adj S s₀ s₁ (m + 1) = nbPair adj S s₀ s₁ (n + 1)) :
    nbPair adj S s₀ s₁ m = nbPair adj S s₀ s₁ n := by
  rw [nbPair_eq, nbPair_eq] at h ⊢
  simp only [Prod.mk.injEq] at h ⊢
  refine ⟨?_, h.1⟩
  rw [← nbWalk_back hsymm h2 h0 h1 h01 m, ← nbWalk_back hsymm h2 h0 h1 h01 n, h.1, h.2]

theorem nbPair_descend {i j : ℕ} (h : nbPair adj S s₀ s₁ i = nbPair adj S s₀ s₁ j) (hij : i ≤ j) :
    nbPair adj S s₀ s₁ 0 = nbPair adj S s₀ s₁ (j - i) := by
  induction i generalizing j with
  | zero => simpa using h
  | succ i ih =>
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have := ih (nbPair_inj hsymm h2 h0 h1 h01 h) (by omega)
    simpa using this

omit hsymm h2 h0 h1 h01 in
theorem nbPair_shift {P : ℕ} (hP : nbPair adj S s₀ s₁ P = nbPair adj S s₀ s₁ 0) (n : ℕ) :
    nbPair adj S s₀ s₁ (n + P) = nbPair adj S s₀ s₁ n := by
  induction n with
  | zero => simpa using hP
  | succ n ih =>
    rw [show n + 1 + P = (n + P) + 1 by omega]
    simp only [nbPair, ih]

end Walk

/-- **Cycle lemma.** In a finite two-regular structure the non-backtracking walk is periodic
with a period `L ≥ 3`, and two of its terms agree exactly when their indices agree modulo
`L`; consecutive terms are adjacent, it never backtracks, and `f i`, `f (i + 2)` are the two
neighbours of `f (i + 1)`. -/
theorem exists_cycle (hsymm : ∀ a b, adj a b → adj b a) (hirr : ∀ a, ¬adj a a)
    (h2 : TwoRegularOn adj S) {s₀ s₁ : α} (h0 : s₀ ∈ S) (h1 : s₁ ∈ S) (h01 : adj s₀ s₁) :
    ∃ (L : ℕ) (f : ℕ → α), 3 ≤ L ∧ f 0 = s₀ ∧ f 1 = s₁ ∧ (∀ i, f i ∈ S) ∧
      (∀ i, adj (f i) (f (i + 1))) ∧ (∀ i, f (i + 2) ≠ f i) ∧
      (∀ i, ∀ x ∈ S, adj (f (i + 1)) x → x = f i ∨ x = f (i + 2)) ∧
      (∀ i, f (i + L) = f i) ∧ (∀ i j, f i = f j ↔ i % L = j % L) := by
  classical
  -- pigeonhole on the pairs, which lie in the finite set `S ×ˢ S`
  have hmem : ∀ n, nbPair adj S s₀ s₁ n ∈ S ×ˢ S := fun n => by
    rw [nbPair_eq, Finset.mem_product]
    exact ⟨nbWalk_mem hsymm h2 h0 h1 h01 n, nbWalk_mem hsymm h2 h0 h1 h01 (n + 1)⟩
  obtain ⟨i, j, hij, hpij⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨nbPair adj S s₀ s₁ n, hmem n⟩ : ↥(S ×ˢ S)))
  simp only [Subtype.mk.injEq] at hpij
  have hex : ∃ P, 0 < P ∧ nbPair adj S s₀ s₁ P = nbPair adj S s₀ s₁ 0 := by
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact ⟨j - i, by omega, (nbPair_descend hsymm h2 h0 h1 h01 hpij h.le).symm⟩
    · exact ⟨i - j, by omega, (nbPair_descend hsymm h2 h0 h1 h01 hpij.symm h.le).symm⟩
  let L := Nat.find hex
  have hLpos : 0 < L := (Nat.find_spec hex).1
  have hLper : nbPair adj S s₀ s₁ L = nbPair adj S s₀ s₁ 0 := (Nat.find_spec hex).2
  have hLmin : ∀ m, 0 < m → m < L → nbPair adj S s₀ s₁ m ≠ nbPair adj S s₀ s₁ 0 :=
    fun m hm hmL he => Nat.find_min hex hmL ⟨hm, he⟩
  have hshift := nbPair_shift hLper
  -- from here on the walk is an abstract function `f`
  obtain ⟨f, hf⟩ : ∃ f : ℕ → α, f = nbWalk adj S s₀ s₁ := ⟨_, rfl⟩
  have hpairf : ∀ n, nbPair adj S s₀ s₁ n = (f n, f (n + 1)) := fun n => by rw [hf]; rfl
  have hper : ∀ i, f (i + L) = f i := fun i => by
    have := congrArg Prod.fst (hshift i)
    rwa [hpairf, hpairf] at this
  have hmemf : ∀ n, f n ∈ S := by rw [hf]; exact nbWalk_mem hsymm h2 h0 h1 h01
  have hadj : ∀ n, adj (f n) (f (n + 1)) := by rw [hf]; exact nbWalk_adj hsymm h2 h0 h1 h01
  have hne : ∀ n, f (n + 2) ≠ f n := by rw [hf]; exact nbWalk_ne hsymm h2 h0 h1 h01
  have hnbrs : ∀ n, ∀ x ∈ S, adj (f (n + 1)) x → x = f n ∨ x = f (n + 2) := by
    rw [hf]; exact nbWalk_nbrs hsymm h2 h0 h1 h01
  have hback : ∀ n, other adj S (f (n + 2)) (f (n + 1)) = f n := by
    rw [hf]; exact nbWalk_back hsymm h2 h0 h1 h01
  have hstep : ∀ n, f (n + 2) = other adj S (f n) (f (n + 1)) := by
    rw [hf]; exact nbWalk_add_two s₀ s₁
  have hmod : ∀ i, f i = f (i % L) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      by_cases hi : i < L
      · rw [Nat.mod_eq_of_lt hi]
      · obtain ⟨k, rfl⟩ : ∃ k, i = k + L := ⟨i - L, by omega⟩
        rw [hper, ih k (by omega), Nat.add_mod_right]
  -- reflection: `f (a + d) = f a` and `f (a + d - 1) = f (a + 1)` is impossible
  have hrefl : ∀ d a, 1 ≤ d → f (a + d) = f a → f (a + d - 1) = f (a + 1) → False := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro a hd hfa hfb
      rcases (show d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with rfl | rfl | hd3
      · exact hirr _ (hfa ▸ hadj a)
      · exact hne a hfa
      · obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
        refine ih e (by omega) (a + 1) (by omega) ?_ ?_
        · rw [show a + 1 + e = a + (e + 2) - 1 by omega, hfb]
        · -- `f (a + e) = other (f (a + e + 2)) (f (a + e + 1)) = other (f a) (f (a + 1))`
          have hb1 := hback (a + e)
          rw [show a + e + 2 = a + (e + 2) by omega, hfa,
            show a + e + 1 = a + (e + 2) - 1 by omega, hfb] at hb1
          rw [show a + 1 + e - 1 = a + e by omega, ← hb1, show a + 1 + 1 = a + 2 from rfl,
            hstep a]
  refine ⟨L, f, ?_, by rw [hf]; rfl, by rw [hf]; rfl, hmemf, hadj, hne, hnbrs, hper, ?_⟩
  · -- `L ≥ 3`
    by_contra hL
    rcases (show L = 1 ∨ L = 2 by omega) with h | h
    · have h' := hper 0
      rw [h] at h'
      exact hirr (f 0) (by have := hadj 0; rwa [h'] at this)
    · have h' := hper 0
      rw [h] at h'
      exact hne 0 h'
  · intro i j
    constructor
    · intro hij'
      rw [hmod i, hmod j] at hij'
      by_contra hne'
      -- two distinct residues `a < b < L` with `f a = f b`
      have key : ∀ a b, a < b → b < L → f a = f b → False := by
        intro a b hab hbL hfab
        by_cases hnext : f (a + 1) = f (b + 1)
        · have hp : nbPair adj S s₀ s₁ a = nbPair adj S s₀ s₁ b := by
            rw [hpairf, hpairf, hfab, hnext]
          exact hLmin (b - a) (by omega) (by omega)
            (nbPair_descend hsymm h2 h0 h1 h01 hp hab.le).symm
        · -- `f (a + 1)` is the neighbour of `f b` other than `f (b + 1)`, i.e. `f (b - 1)`
          obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
          have hn := hnbrs b' (f (a + 1)) (hmemf _) (by have := hadj a; rwa [hfab] at this)
          rcases hn with hn | hn
          · exact hrefl (b' + 1 - a) a (by omega)
              (by rw [show a + (b' + 1 - a) = b' + 1 by omega]; exact hfab.symm)
              (by rw [show a + (b' + 1 - a) - 1 = b' by omega]; exact hn.symm)
          · exact hnext (by rw [hn])
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · exact key _ _ h (Nat.mod_lt _ hLpos) hij'
      · exact key _ _ h (Nat.mod_lt _ hLpos) hij'.symm
    · intro hij'
      rw [hmod i, hmod j, hij']

end TwoRegular

end MathProofs.ErdosGyarfas.DiameterFour
