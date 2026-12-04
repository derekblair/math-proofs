module

public import K4D9Q.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
K4D9Q.Sound — soundness of the min-degree-deletion classification step (native, Neon review pending).
`Good n cores L disc h`: the graph `h` on the labels `< n` contains a listed core or an 8-cycle, or (if `disc`) is
disconnected, or is isomorphic to a listed class. `level_step`: if every graph on `n` labels with `≥ thp` edges is `Good`
for the class list `Lp` (no disconnection outcome), and `extOK` holds for every class of `Lp`, then every graph on `n + 1`
labels with edge count in `[th, Emax]` is `Good` for `L`. Deleting a minimum-degree vertex `v` (moved to label `n`) leaves
`≥ thp` edges by `(n + 1) · deg v ≤ 2 e` (`hth`).
-/

@[expose] public section
namespace K4D9Q
open K4D9C K4D9P

def Sym (h : Nat → Nat → Bool) (n : Nat) : Prop := ∀ a < n, ∀ b < n, h a b = h b a
def Irr (h : Nat → Nat → Bool) (n : Nat) : Prop := ∀ a < n, h a a = false
def Bij (σ : Nat → Nat) (n : Nat) : Prop := (∀ a < n, σ a < n) ∧ ∀ a < n, ∀ b < n, σ a = σ b → a = b
def rl (h : Nat → Nat → Bool) (σ : Nat → Nat) : Nat → Nat → Bool := fun a b => h (σ a) (σ b)

def Good (n : Nat) (cores : List Core) (L : List (List Nat)) (disc : Bool) (h : Nat → Nat → Bool) : Prop :=
  (∃ c < cores.length, ∃ φ : Nat → Nat, Bij' φ (cores.getD c (0, [])).1 n ∧
      ∀ p ∈ (cores.getD c (0, [])).2, h (φ p.1) (φ p.2) = true) ∨
  (∃ φ : Nat → Nat, Bij' φ 8 n ∧ ∀ i < 8, h (φ i) (φ ((i + 1) % 8)) = true) ∨
  (disc = true ∧ ∃ P : Nat → Bool, (∃ a < n, P a = true) ∧ (∃ b < n, P b = false) ∧
      ∀ a < n, ∀ b < n, P a = true → P b = false → h a b = false) ∨
  (∃ j < L.length, ∃ σ : Nat → Nat, Bij σ n ∧ ∀ a < n, ∀ b < n, adjR (L.getD j []) a b = h (σ a) (σ b))
where
  /-- injective map from `[0, k)` into `[0, n)` -/
  Bij' (φ : Nat → Nat) (k n : Nat) : Prop := (∀ i < k, φ i < n) ∧ ∀ i < k, ∀ j < k, φ i = φ j → i = j

/-! ### sums -/

theorem sumR_eq (f : Nat → Nat) : ∀ n, sumR f n = ∑ a ∈ Finset.range n, f a
  | 0 => rfl
  | n + 1 => by rw [sumR, sumR_eq f n, Finset.sum_range_succ]

theorem sumR_congr (f g : Nat → Nat) : ∀ n, (∀ a < n, f a = g a) → sumR f n = sumR g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumR]; rw [sumR_congr f g n (fun a ha => h a (by omega)), h n (by omega)]

theorem sumR_add (f g : Nat → Nat) : ∀ n, sumR (fun a => f a + g a) n = sumR f n + sumR g n
  | 0 => rfl
  | n + 1 => by simp only [sumR]; rw [sumR_add f g n]; omega

theorem Bij.surj {σ : Nat → Nat} {n : Nat} (hσ : Bij σ n) : ∀ y < n, ∃ a < n, σ a = y := by
  intro y hy
  have hmaps : Set.MapsTo σ (Finset.range n : Set Nat) (Finset.range n : Set Nat) := by
    intro a ha; simp only [Finset.coe_range, Set.mem_Iio] at ha ⊢; exact hσ.1 a ha
  have hinj : Set.InjOn σ (Finset.range n : Set Nat) := by
    intro a ha b hb hab; simp only [Finset.coe_range, Set.mem_Iio] at ha hb; exact hσ.2 a ha b hb hab
  have hsurj := Finset.surjOn_of_injOn_of_card_le σ hmaps hinj le_rfl
  obtain ⟨a, ha, hay⟩ := hsurj (by simpa using hy)
  exact ⟨a, by simpa using ha, hay⟩

theorem sumR_perm (f : Nat → Nat) {σ : Nat → Nat} {n : Nat} (hσ : Bij σ n) :
    sumR (fun a => f (σ a)) n = sumR f n := by
  rw [sumR_eq, sumR_eq]
  refine Finset.sum_nbij σ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha; simp only [Finset.mem_range] at ha ⊢; exact hσ.1 a ha
  · intro a ha b hb hab; simp only [Finset.coe_range, Set.mem_Iio] at ha hb; exact hσ.2 a ha b hb hab
  · intro y hy
    simp only [Finset.coe_range, Set.mem_Iio] at hy
    obtain ⟨a, ha, hay⟩ := hσ.surj y hy
    exact ⟨a, by simpa using ha, hay⟩

theorem cnt_congr (f g : Nat → Bool) (n : Nat) (h : ∀ a < n, f a = g a) : cnt f n = cnt g n :=
  sumR_congr _ _ n (fun a ha => by rw [h a ha])

theorem cnt_perm (f : Nat → Bool) {σ : Nat → Nat} {n : Nat} (hσ : Bij σ n) : cnt (fun a => f (σ a)) n = cnt f n :=
  sumR_perm (fun a => if f a then 1 else 0) hσ

/-! ### degrees and edge counts -/

theorem ec_congr (h k : Nat → Nat → Bool) : ∀ n, (∀ a < n, ∀ b < n, h a b = k a b) → ec h n = ec k n
  | 0, _ => rfl
  | n + 1, hh => by
    simp only [ec]
    rw [ec_congr h k n (fun a ha b hb => hh a (by omega) b (by omega)),
      cnt_congr _ _ n (fun a ha => hh a (by omega) n (by omega))]

theorem dg_congr (h k : Nat → Nat → Bool) (n a : Nat) (hh : ∀ b < n, h a b = k a b) : dg h n a = dg k n a :=
  cnt_congr _ _ n (fun b hb => by rw [hh b hb])

theorem dg_succ (h : Nat → Nat → Bool) (n a : Nat) :
    dg h (n + 1) a = dg h n a + (if (n != a && h a n) then 1 else 0) := rfl

theorem dg_last (h : Nat → Nat → Bool) (n : Nat) (hs : Sym h (n + 1)) :
    dg h (n + 1) n = cnt (fun a => h a n) n := by
  unfold dg cnt
  simp only [sumR, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false, Nat.add_zero]
  apply sumR_congr
  intro a ha
  have : (a != n) = true := by simp; omega
  simp only [this, Bool.true_and, hs n (by omega) a (by omega)]

/-- handshake: `Σ_{a<n} deg a = 2 e` -/
theorem handshake (h : Nat → Nat → Bool) : ∀ n, Sym h n → sumR (dg h n) n = 2 * ec h n
  | 0, _ => rfl
  | n + 1, hs => by
    have hs' : Sym h n := fun a ha b hb => hs a (by omega) b (by omega)
    have ih := handshake h n hs'
    have h1 : sumR (dg h (n + 1)) n = sumR (dg h n) n + cnt (fun a => h a n) n := by
      rw [show cnt (fun a => h a n) n = sumR (fun a => if h a n then 1 else 0) n from rfl, ← sumR_add]
      apply sumR_congr
      intro a ha
      rw [dg_succ]
      have : (n != a) = true := by simp; omega
      rw [this, Bool.true_and]
    show sumR (dg h (n + 1)) n + dg h (n + 1) n = 2 * (ec h n + cnt (fun a => h a n) n)
    rw [h1, ih, dg_last h n hs]; omega

theorem exists_min (f : Nat → Nat) : ∀ m, 0 < m → ∃ v < m, ∀ a < m, f v ≤ f a
  | 0, h => absurd h (by decide)
  | 1, _ => ⟨0, by omega, fun a ha => by rw [show a = 0 by omega]⟩
  | m + 2, _ => by
    obtain ⟨v, hv, hmin⟩ := exists_min f (m + 1) (by omega)
    by_cases hc : f v ≤ f (m + 1)
    · exact ⟨v, by omega, fun a ha => by
        rcases Nat.lt_or_ge a (m + 1) with h | h
        · exact hmin a h
        · rw [show a = m + 1 by omega]; exact hc⟩
    · exact ⟨m + 1, by omega, fun a ha => by
        rcases Nat.lt_or_ge a (m + 1) with h | h
        · have := hmin a h; omega
        · rw [show a = m + 1 by omega]⟩

theorem sumR_ge (f : Nat → Nat) (c : Nat) : ∀ m, (∀ a < m, c ≤ f a) → m * c ≤ sumR f m
  | 0, _ => by simp [sumR]
  | m + 1, h => by
    have := sumR_ge f c m (fun a ha => h a (by omega))
    have := h m (by omega)
    simp only [sumR]; rw [Nat.succ_mul]; omega

/-! ### relabelling -/

theorem Bij.comp {σ τ : Nat → Nat} {n : Nat} (hσ : Bij σ n) (hτ : Bij τ n) : Bij (fun a => σ (τ a)) n :=
  ⟨fun a ha => hσ.1 _ (hτ.1 a ha), fun a ha b hb h => hτ.2 a ha b hb (hσ.2 _ (hτ.1 a ha) _ (hτ.1 b hb) h)⟩

theorem dg_rl (h : Nat → Nat → Bool) {σ : Nat → Nat} {n : Nat} (hσ : Bij σ n) {a : Nat} (ha : a < n) :
    dg (rl h σ) n a = dg h n (σ a) := by
  unfold dg
  rw [← cnt_perm (fun b => b != σ a && h (σ a) b) hσ]
  apply cnt_congr
  intro b hb
  show (b != a && h (σ a) (σ b)) = (σ b != σ a && h (σ a) (σ b))
  by_cases hab : b = a
  · subst hab; simp
  · have : σ b ≠ σ a := fun h => hab (hσ.2 b hb a ha h)
    have h1 : (b != a) = true := by simpa using hab
    have h2 : (σ b != σ a) = true := by simpa using this
    rw [h1, h2]

theorem Sym.rl {h : Nat → Nat → Bool} {n : Nat} (hs : Sym h n) {σ : Nat → Nat} (hσ : Bij σ n) : Sym (rl h σ) n :=
  fun a ha b hb => hs _ (hσ.1 a ha) _ (hσ.1 b hb)

theorem Irr.rl {h : Nat → Nat → Bool} {n : Nat} (hi : Irr h n) {σ : Nat → Nat} (hσ : Bij σ n) : Irr (rl h σ) n :=
  fun a ha => hi _ (hσ.1 a ha)

theorem ec_rl (h : Nat → Nat → Bool) {σ : Nat → Nat} {n : Nat} (hσ : Bij σ n) (hs : Sym h n) :
    ec (rl h σ) n = ec h n := by
  have h1 := handshake (rl h σ) n (hs.rl hσ)
  have h2 := handshake h n hs
  have h3 : sumR (dg (rl h σ) n) n = sumR (dg h n) n := by
    rw [← sumR_perm (dg h n) hσ]
    exact sumR_congr _ _ n (fun a ha => dg_rl h hσ ha)
  omega

theorem Good.of_rl {n : Nat} {cores : List Core} {L : List (List Nat)} {disc : Bool} {h : Nat → Nat → Bool}
    {ρ : Nat → Nat} (hρ : Bij ρ n) (hg : Good n cores L disc (rl h ρ)) : Good n cores L disc h := by
  rcases hg with ⟨c, hc, φ, hφ, he⟩ | ⟨φ, hφ, he⟩ | ⟨hd, P, ⟨a0, ha0, hPa⟩, ⟨b0, hb0, hPb⟩, hcut⟩ | ⟨j, hj, σ, hσ, hiso⟩
  · exact Or.inl ⟨c, hc, fun i => ρ (φ i), ⟨fun i hi => hρ.1 _ (hφ.1 i hi),
      fun i hi j hj h => hφ.2 i hi j hj (hρ.2 _ (hφ.1 i hi) _ (hφ.1 j hj) h)⟩, he⟩
  · exact Or.inr (Or.inl ⟨fun i => ρ (φ i), ⟨fun i hi => hρ.1 _ (hφ.1 i hi),
      fun i hi j hj h => hφ.2 i hi j hj (hρ.2 _ (hφ.1 i hi) _ (hφ.1 j hj) h)⟩, he⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨hd, fun x => (List.range n).any fun a => ρ a == x && P a,
      ⟨ρ a0, hρ.1 a0 ha0, ?_⟩, ⟨ρ b0, hρ.1 b0 hb0, ?_⟩, ?_⟩))
    · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]; exact ⟨a0, ha0, rfl, hPa⟩
    · simp only [List.any_eq_false, List.mem_range, Bool.and_eq_true, beq_iff_eq, not_and]
      intro a ha h; rw [hρ.2 a ha b0 hb0 h, hPb]; simp
    · intro x hx y hy hPx hPy
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hPx
      obtain ⟨a, ha, rfl, hPa⟩ := hPx
      obtain ⟨b, hb, rfl⟩ := hρ.surj y hy
      have hPb : P b = false := by
        cases hpb : P b
        · rfl
        · exfalso
          have : ((List.range n).any fun a => ρ a == ρ b && P a) = true := by
            simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]; exact ⟨b, hb, rfl, hpb⟩
          simp only at hPy; rw [hPy] at this; exact absurd this (by decide)
      exact hcut a ha b hb hPa hPb
  · exact Or.inr (Or.inr (Or.inr ⟨j, hj, fun a => ρ (σ a), hρ.comp hσ, hiso⟩))

end K4D9Q
end
