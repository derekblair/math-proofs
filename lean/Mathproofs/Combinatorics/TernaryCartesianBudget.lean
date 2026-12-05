import Mathproofs.Combinatorics.HammingBurningCoverMass

namespace TernaryCover
universe u

/-! Pure finite union-budget bridge. Every charge bounds the count on
the candidate rectangle, not necessarily the size of the whole ball. -/

def cartesian {α : Type u} : List (List α) → List (List α)
  | [] => [[]]
  | a :: as => a.flatMap fun x => (cartesian as).map (x :: ·)

def InChoices {α : Type u} : List (List α) → List α → Prop
  | [], [] => True
  | a :: as, x :: xs => x ∈ a ∧ InChoices as xs
  | _, _ => False

theorem mem_cartesian_iff {α : Type u} (A : List (List α)) (w : List α) :
    w ∈ cartesian A ↔ InChoices A w := by
  induction A generalizing w with
  | nil => cases w <;> simp [cartesian, InChoices]
  | cons a as ih =>
    cases w with
    | nil => simp [cartesian, InChoices, List.mem_flatMap, List.mem_map]
    | cons x xs =>
      simp only [cartesian, InChoices, List.mem_flatMap, List.mem_map, List.cons.injEq]
      constructor
      · rintro ⟨y,hy,ys,hys,rfl,rfl⟩
        exact ⟨hy, (ih _).mp hys⟩
      · rintro ⟨hx,hxs⟩
        exact ⟨x,hx,xs,(ih _).mpr hxs,rfl,rfl⟩

theorem inChoices_length {α : Type u} (A : List (List α)) (w : List α)
    (h : InChoices A w) : w.length = A.length := by
  induction A generalizing w with
  | nil => cases w <;> simp_all [InChoices]
  | cons a as ih =>
    cases w with
    | nil => simp [InChoices] at h
    | cons x xs =>
      exact congrArg Nat.succ (ih _ h.2)

theorem flatMap_cons_length {α : Type u} (xs : List α) (ws : List (List α)) :
    (xs.flatMap fun x => ws.map (x :: ·)).length = xs.length * ws.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem cartesian_card {α : Type u} (A : List (List α)) :
    (cartesian A).length = (A.map List.length).prod := by
  induction A with
  | nil => rfl
  | cons a as ih =>
    rw [cartesian, flatMap_cons_length, ih]
    rfl

theorem capacities_le_charges {α : Type u} (xs : List α)
    (rows : List ((α → Bool) × Nat))
    (h : ∀ r ∈ rows, count r.1 xs ≤ r.2) :
    capacities xs (rows.map Prod.fst) ≤ (rows.map Prod.snd).sum := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    have hr : count r.1 xs ≤ r.2 := h r List.mem_cons_self
    have hs := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [capacities, List.map_cons, List.sum_cons] at hs ⊢
    exact Nat.add_le_add hr hs

theorem count_false_on {α : Type u} (xs : List α) (p : α → Bool)
    (h : ∀ x ∈ xs, p x = false) : count p xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp [count,bit,hx,hs]

theorem count_true_on {α : Type u} (xs : List α) (p : α → Bool)
    (h : ∀ x ∈ xs, p x = true) : count p xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp [count,bit,hx,hs,Nat.add_comm]

theorem exists_count_positive {α : Type u} (xs : List α) (p : α → Bool)
    (h : 0 < count p xs) : ∃ x ∈ xs, p x = true := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases hp : p x with
    | false =>
      have h' : 0 < count p xs := by simpa [count,bit,hp] using h
      obtain ⟨y,hy,hy'⟩ := ih h'
      exact ⟨y,List.mem_cons_of_mem _ hy,hy'⟩
    | true => exact ⟨x,List.mem_cons_self,hp⟩

theorem count_outside_add_over {α : Type u} (xs : List α) (bs : List (α → Bool)) :
    count (outside bs) xs + count (over bs) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : over bs x <;> simp [count, outside, hp, bit] at ⊢ <;> omega

theorem exists_avoiding_charges {α : Type u} (xs : List α)
    (rows : List ((α → Bool) × Nat))
    (hrows : ∀ r ∈ rows, count r.1 xs ≤ r.2)
    (hbudget : (rows.map Prod.snd).sum < xs.length) :
    ∃ x ∈ xs, ∀ row ∈ rows, row.1 x = false := by
  have hb := Nat.le_trans (count_over_le xs (rows.map Prod.fst))
    (capacities_le_charges xs rows hrows)
  have htotal := count_outside_add_over xs (rows.map Prod.fst)
  obtain ⟨x,hx,hx'⟩ := exists_count_positive xs (outside (rows.map Prod.fst)) (by omega)
  refine ⟨x,hx,?_⟩
  have hn : over (rows.map Prod.fst) x = false := by simpa [outside] using hx'
  intro r hr
  cases he : r.1 x
  · rfl
  · have hmem : r.1 ∈ rows.map Prod.fst := List.mem_map.mpr ⟨r,hr,rfl⟩
    have hy : over (rows.map Prod.fst) x = true :=
      List.any_eq_true.mpr ⟨r.1,hmem,he⟩
    rw [hn] at hy
    contradiction

/-- Top-level budget rule for three initial forbidden predicates. Local
geometry supplies their pointwise avoidance on the Cartesian choices; no
independence or disjointness of the charged tail predicates is assumed. -/
theorem three_initial_cartesian_budget {α : Type u} (A : List (List α))
    (p₀ p₁ p₂ : List α → Bool) (tail : List ((List α → Bool) × Nat))
    (hfirst : ∀ w, InChoices A w → p₀ w = false ∧ p₁ w = false ∧ p₂ w = false)
    (hrows : ∀ r ∈ tail, count r.1 (cartesian A) ≤ r.2)
    (hbudget : (tail.map Prod.snd).sum < (A.map List.length).prod) :
    ∃ w, InChoices A w ∧ w.length = A.length ∧
      p₀ w = false ∧ p₁ w = false ∧ p₂ w = false ∧
      ∀ r ∈ tail, r.1 w = false := by
  obtain ⟨w,hw,ht⟩ := exists_avoiding_charges (cartesian A) tail hrows
    (by simpa only [cartesian_card] using hbudget)
  have h := (mem_cartesian_iff _ _).mp hw
  obtain ⟨h₀,h₁,h₂⟩ := hfirst w h
  exact ⟨w,h,inChoices_length _ _ h,h₀,h₁,h₂,ht⟩

#print axioms cartesian_card
#print axioms exists_avoiding_charges
#print axioms three_initial_cartesian_budget
end TernaryCover
