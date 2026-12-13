import MathProofs.FranklTwelve.Fives

/-!
# Small pairs forced by negative shares

Apply the supports and weights of Vučković–Živković (2017), Table I, rows 25 and 32.
The forbidden pairs used here are a subset of the earlier configurations in their
table. The argument gives a necessary condition on any twelve-point obstruction.
-/

namespace FranklHeightSix.VZ

open Finset Poonen VaughanCert BM11Cert

variable {F : Finset (Finset ℕ)} {h : ℕ}

/-- The three arguments are the two sizes and the size of the union.
The alternatives are two distinct triples, a disjoint triple and quadruple,
two distinct quadruples meeting in at least two points, or a quadruple in a five-set. -/
def pattern (a b u : ℕ) : Bool :=
  (a == 3 && b == 3 && 3 < u) ||
  (a == 3 && b == 4 && u == 7) ||
  (a == 4 && b == 4 && 4 < u && u ≤ 6) ||
  (a == 4 && b == 5 && u == 5)

def HasPair (F : Finset (Finset ℕ)) : Prop :=
  ∃ A ∈ F, ∃ D ∈ F, pattern A.card D.card (A ∪ D).card = true

namespace Row

variable (r : Row)

/-- A code which would yield a forbidden pair with the whole support. -/
def initial (k : ℕ) : List ℕ :=
  r.order.filter fun x => pattern r.m (k + r.size x) (k + r.m)

/-- Codes which would yield a forbidden pair with the chosen member. -/
def conflicts (k x : ℕ) : List ℕ :=
  r.order.filter fun y => pattern (k + r.size x) (k + r.size y) (k + r.size (Nat.lor x y))

/-- Split on a short list of codes before running the share test. -/
def splitCheck (k d : ℕ) : List ℕ → List ℕ → List ℕ → Bool
  | [], ban, req => r.check k d ban req
  | x :: xs, ban, req =>
    splitCheck k d xs (x :: ban) req &&
      (ban.contains x || splitCheck k d xs (r.conflicts k x ++ ban) (x :: req))

def pairCheck (k d : ℕ) (xs : List ℕ) :=
  r.splitCheck k d xs (r.initial k) []

variable {r} {k d : ℕ} {B : Finset ℕ}

theorem Cube.pairs (c : r.Cube F k B) (v : r.Valid) (hd : ∀ A ∈ F, d ≤ A.card)
    (none : ¬HasPair F) {xs : List ℕ} (test : r.pairCheck k d xs = true) :
    (r.target k : ℤ) ≤ r.share k B := by
  have hstart : ∀ x ∈ r.initial k, x ∉ B := by
    intro x hx hxB
    obtain ⟨S, hs, A, ha, hS, hA, hu⟩ := c.sizes x hxB
    apply none
    refine ⟨_, hs, _, ha, ?_⟩
    rw [hS, hA, hu]
    exact (List.mem_filter.mp hx).2
  have hconf : ∀ x ∈ B, ∀ y ∈ r.conflicts k x, y ∉ B := by
    intro x hx y hy hyB
    obtain ⟨f, -, hf, hun⟩ := c.realization
    apply none
    refine ⟨_, (hf x hx).1, _, (hf y hyB).1, ?_⟩
    rw [(hf x hx).2, (hf y hyB).2, hun x hx y hyB, (hf _ (c.unions x hx y hyB)).2]
    exact (List.mem_filter.mp hy).2
  suffices aux : ∀ ban req, r.splitCheck k d xs ban req = true →
      (∀ x ∈ ban, x ∉ B) → (∀ x ∈ req, x ∈ B) → (r.target k : ℤ) ≤ r.share k B from
    aux _ _ test hstart (by simp)
  clear test
  induction xs with
  | nil => exact fun _ _ => c.lower v hd
  | cons x xs ih =>
    intro ban req good hn hi
    rw [splitCheck, Bool.and_eq_true] at good
    by_cases hx : x ∈ B
    · have ha : x ∉ ban := fun hm => hn _ hm hx
      have ht := good.2
      simp only [List.contains_eq_mem, decide_eq_false ha, Bool.false_or] at ht
      refine ih _ _ ht ?_ ?_
      · intro y hy
        exact (List.mem_append.mp hy).elim (hconf _ hx y) (hn y)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | h
        · exact hx
        · exact hi _ h
    · refine ih _ _ good.1 ?_ hi
      intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact hx
      · exact hn _ h

end Row

abbrev row25 : Row := ⟨3, 3, 1, wt3 1 1 1, [7], ord_unif3⟩

abbrev row32 : Row := ⟨4, 5, 2, wt4 1 1 1 1, [15], ord_unif4⟩

theorem valid25 : row25.Valid := by
  refine ⟨?_, hord_unif3, by decide⟩
  intro s
  change wt3 1 1 1 (encFin (m := 3) s) = s.card
  rw [sum_fin_eq_wt3]
  have h : (![1, 1, 1] : Fin 3 → ℕ) = fun _ => 1 := by
    funext i
    fin_cases i <;> rfl
  simp [h]

theorem valid32 : row32.Valid := by
  refine ⟨?_, hord_unif4, by decide⟩
  intro s
  change wt4 1 1 1 1 (encFin (m := 4) s) = s.card
  rw [Vaughan.sum_fin_eq_wt4]
  have h : (![1, 1, 1, 1] : Fin 4 → ℕ) = fun _ => 1 := by
    funext i
    fin_cases i <;> rfl
  simp [h]

private theorem bound25 (hd : ∀ A ∈ F, 3 ≤ A.card) (hn : ¬HasPair F)
    (k : ℕ) (hk : k ≤ 12 - row25.m) (B : Finset ℕ) (c : row25.Cube F k B) :
    (row25.target k : ℤ) ≤ row25.share k B := by
  change k ≤ 9 at hk
  interval_cases k
  · exact c.simple valid25 hd rfl
  · exact c.pairs valid25 hd hn (xs := []) rfl
  · exact c.pairs valid25 hd hn (xs := [3, 5, 6]) rfl
  · exact c.pairs valid25 hd hn (xs := [1, 2, 4]) rfl
  · exact c.pairs valid25 hd hn (xs := []) rfl
  all_goals exact c.simple valid25 hd rfl

private theorem bound32 (hd : ∀ A ∈ F, 4 ≤ A.card) (hn : ¬HasPair F)
    (k : ℕ) (hk : k ≤ 12 - row32.m) (B : Finset ℕ) (c : row32.Cube F k B) :
    (row32.target k : ℤ) ≤ row32.share k B := by
  change k ≤ 8 at hk
  interval_cases k
  · exact c.simple valid32 hd rfl
  · exact c.simple valid32 hd rfl
  · exact c.pairs valid32 hd hn (xs := []) rfl
  · exact c.pairs valid32 hd hn (xs := [1, 2, 4, 8]) rfl
  · exact c.pairs valid32 hd hn (xs := [0]) rfl
  all_goals exact c.simple valid32 hd rfl

/-- A counterexample has a pair of one of the four indicated types. -/
theorem forced_pair (hc : Counterexample h F) (h12 : (ground F).card = 12) :
    HasPair F := by
  by_contra hn
  have hd : ∀ A ∈ F, 3 ≤ A.card := fun _ ha => hc.three_le_card ha
  by_cases ht : ∃ A ∈ F, A.card = 3
  · obtain ⟨A, ha, heq⟩ := ht
    obtain ⟨e, he, hs⟩ := enumerate heq
    have hm : univ.image e ∈ F := hs.symm ▸ ha
    refine Row.exclude valid25 hc h12 he hm (by decide) ?_ (bound25 hd hn)
    intro x hx
    change x ∈ [7] at hx
    rw [List.mem_singleton] at hx
    exact gen he univ hm (by rw [hx]; decide)
  have hd' : ∀ A ∈ F, 4 ≤ A.card := by
    intro A ha
    have := hd A ha
    have : A.card ≠ 3 := fun h => ht ⟨A, ha, h⟩
    omega
  obtain ⟨A, ha, hA⟩ := small_member hc h12
  obtain ⟨e, he, hs⟩ := enumerate (hA.resolve_left fun h => ht ⟨A, ha, h⟩)
  have hm : univ.image e ∈ F := hs.symm ▸ ha
  refine Row.exclude valid32 hc h12 he hm (by decide) ?_ (bound32 hd' hn)
  intro x hx
  change x ∈ [15] at hx
  rw [List.mem_singleton] at hx
  exact gen he univ hm (by rw [hx]; decide)

end FranklHeightSix.VZ
