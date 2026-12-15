import Mathlib

/-! The Batcher bitonic comparison schedule on 2^w wires.
The schedule counts, wire bounds, zero-one principle and split-arc step are verified here. -/
namespace Mathproofs.MatrixExponent.Batcher

structure Comparator where
  left : ℕ
  right : ℕ
  ascending : Bool
  deriving DecidableEq, Repr

def Comparator.shift (d : ℕ) (c : Comparator) : Comparator :=
  ⟨c.left + d, c.right + d, c.ascending⟩

def merge : ℕ → Bool → List Comparator
  | 0, _ => []
  | w + 1, asc =>
    let h := 2 ^ w
    let q := merge w asc
    ((List.range h).map fun i => ⟨i, i + h, asc⟩) ++ q ++ q.map (Comparator.shift h)

def sort : ℕ → Bool → List Comparator
  | 0, _ => []
  | w + 1, asc =>
    sort w true ++ (sort w false).map (Comparator.shift (2 ^ w)) ++ merge (w + 1) asc

theorem merge_count (w : ℕ) (asc : Bool) : 2 * (merge w asc).length = 2 ^ w * w := by
  induction w with
  | zero => simp [merge]
  | succ w ih =>
    simp only [merge, List.length_append, List.length_map, List.length_range]
    calc
      2 * (2 ^ w + (merge w asc).length + (merge w asc).length) =
          2 * 2 ^ w + 2 * (2 * (merge w asc).length) := by omega
      _ = 2 ^ (w + 1) * (w + 1) := by rw [ih, pow_succ]; ring

theorem sort_count (w : ℕ) (asc : Bool) : 4 * (sort w asc).length = 2 ^ w * w * (w + 1) := by
  induction w generalizing asc with
  | zero => simp [sort]
  | succ w ih =>
    simp only [sort, List.length_append, List.length_map]
    calc
      4 * ((sort w true).length + (sort w false).length + (merge (w + 1) asc).length) =
          4 * (sort w true).length + 4 * (sort w false).length +
            2 * (2 * (merge (w + 1) asc).length) := by omega
      _ = 2 ^ (w + 1) * (w + 1) * (w + 1 + 1) := by
        rw [ih true, ih false, merge_count, pow_succ]; ring

example : (sort 4 true).length = 80 := by decide

#print axioms merge_count
#print axioms sort_count

end Mathproofs.MatrixExponent.Batcher

namespace Mathproofs.MatrixExponent.Batcher

/-- Every generated comparator has two distinct, in-range wire coordinates. -/
def Bounded (n : ℕ) (c : Comparator) : Prop :=
  c.left < c.right ∧ c.right < n

private theorem bounded_shift {n d : ℕ} {c : Comparator} (h : Bounded n c) :
    Bounded (n + d) (c.shift d) := by
  unfold Bounded Comparator.shift at *
  exact ⟨Nat.add_lt_add_right h.1 d, Nat.add_lt_add_right h.2 d⟩

private theorem bounded_mono {n m : ℕ} {c : Comparator}
    (h : Bounded n c) (hn : n ≤ m) : Bounded m c :=
  ⟨h.1, lt_of_lt_of_le h.2 hn⟩

theorem merge_bounded (w : ℕ) (asc : Bool) :
    ∀ c ∈ merge w asc, Bounded (2 ^ w) c := by
  induction w with
  | zero =>
      simp [merge]
  | succ w ih =>
      intro c hc
      simp only [merge, List.mem_append, List.mem_map, List.mem_range] at hc
      rw [pow_succ, Nat.mul_two]
      rcases hc with (⟨i, hi, rfl⟩ | hc) | ⟨d, hd, rfl⟩
      · change i < i + 2 ^ w ∧ i + 2 ^ w < 2 ^ w + 2 ^ w
        have hpow : 0 < (2 : ℕ) ^ w := by positivity
        omega
      · exact bounded_mono (ih c hc) (Nat.le_add_right ..)
      · exact bounded_shift (ih d hd)

theorem sort_bounded (w : ℕ) (asc : Bool) :
    ∀ c ∈ sort w asc, Bounded (2 ^ w) c := by
  induction w generalizing asc with
  | zero =>
      simp [sort]
  | succ w ih =>
      intro c hc
      simp only [sort, List.mem_append, List.mem_map] at hc
      rcases hc with (hc | ⟨d, hd, rfl⟩) | hc
      · rw [pow_succ, Nat.mul_two]
        exact bounded_mono (ih true c hc) (Nat.le_add_right ..)
      · rw [pow_succ, Nat.mul_two]
        exact bounded_shift (ih false d hd)
      · exact merge_bounded (w + 1) asc c hc

/-- A comparator reads both old inputs, then places min and max according to its direction. -/
def Comparator.run {α : Type*} [LinearOrder α] (c : Comparator)
    (x : ℕ → α) (i : ℕ) : α :=
  if i = c.left then
    if c.ascending then min (x c.left) (x c.right) else max (x c.left) (x c.right)
  else if i = c.right then
    if c.ascending then max (x c.left) (x c.right) else min (x c.left) (x c.right)
  else x i

/-- Run the comparators in list order. Values outside the named wires are unchanged. -/
def execute {α : Type*} [LinearOrder α] (cs : List Comparator)
    (x : ℕ → α) : ℕ → α :=
  cs.foldl (fun y c => c.run y) x

theorem Comparator.run_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    (c : Comparator) (f : α → β) (hf : Monotone f) (x : ℕ → α) :
    c.run (f ∘ x) = f ∘ c.run x := by
  funext i
  have hmin : min (f (x c.left)) (f (x c.right)) = f (min (x c.left) (x c.right)) := by
    rcases le_total (x c.left) (x c.right) with h | h
    · simp [min_eq_left h, min_eq_left (hf h)]
    · simp [min_eq_right h, min_eq_right (hf h)]
  have hmax : max (f (x c.left)) (f (x c.right)) = f (max (x c.left) (x c.right)) := by
    rcases le_total (x c.left) (x c.right) with h | h
    · simp [max_eq_right h, max_eq_right (hf h)]
    · simp [max_eq_left h, max_eq_left (hf h)]
  simp only [Comparator.run, Function.comp_apply]
  split_ifs <;> first | exact hmin | exact hmax | rfl

theorem execute_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    (cs : List Comparator) (f : α → β) (hf : Monotone f) (x : ℕ → α) :
    execute cs (f ∘ x) = f ∘ execute cs x := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
      simp only [execute, List.foldl_cons]
      change execute cs (c.run (f ∘ x)) = f ∘ execute cs (c.run x)
      rw [c.run_map f hf x, ih]

/-- The Boolean threshold is false strictly below its cut and true at or above it. -/
def threshold {α : Type*} [LinearOrder α] (a x : α) : Bool :=
  decide (a ≤ x)

theorem threshold_monotone {α : Type*} [LinearOrder α] (a : α) :
    Monotone (threshold a) := by
  intro x y hxy
  by_cases hx : a ≤ x
  · have hy := le_trans hx hxy
    simp [threshold, hx, hy]
  · simp [threshold, hx]

/-- Generic zero-one principle for the increasing-output property on a prefix. -/
theorem execute_sorted_of_bools {α : Type*} [LinearOrder α]
    (cs : List Comparator) (n : ℕ)
    (hbool : ∀ x : ℕ → Bool, ∀ i j, i ≤ j → j < n →
      execute cs x i ≤ execute cs x j)
    (x : ℕ → α) (i j : ℕ) (hij : i ≤ j) (hj : j < n) :
    execute cs x i ≤ execute cs x j := by
  by_contra h
  have ha : ¬ execute cs x i ≤ execute cs x j := h
  let f : α → Bool := threshold (execute cs x i)
  have hh := hbool (f ∘ x) i j hij hj
  rw [execute_map cs f (threshold_monotone _) x] at hh
  have hh' : (true : Bool) ≤ false := by
    simpa [f, threshold, ha] using hh
  exact (by decide : ¬ (true : Bool) ≤ false) hh'

#print axioms merge_bounded
#print axioms sort_bounded
#print axioms execute_map
#print axioms execute_sorted_of_bools

end Mathproofs.MatrixExponent.Batcher


namespace Mathproofs.MatrixExponent.Batcher

/-- Swap the two representatives of one residue in a segment of length 2n. -/
def antipode (n t : ℕ) : ℕ :=
  if t < n then t + n else t - n

theorem antipode_offsets {n t : ℕ} (ht : t < n + n) :
    min t (antipode n t) = t % n ∧
    max t (antipode n t) = t % n + n := by
  by_cases h : t < n
  · simp [antipode, h, Nat.mod_eq_of_lt h]
  · have hn : n ≤ t := Nat.le_of_not_gt h
    have hlt : t - n < n := by omega
    have hm : t % n = t - n := by
      calc
        t % n = ((t - n) + n) % n := by rw [Nat.sub_add_cancel hn]
        _ = (t - n) % n := Nat.add_mod_right _ _
        _ = t - n := Nat.mod_eq_of_lt hlt
    simp [antipode, h, hm, Nat.sub_add_cancel hn]

/-- If the zero arc fits in one half, antipodal min puts its projection in the
first half, while max has no zero at all. For a longer zero arc the first half
is all zero, and max puts the excess length into the second half. -/
theorem antipode_zero_arc {n t z : ℕ} (ht : t < n + n) :
    ((t < z ∨ antipode n t < z) ↔ t % n < min z n) ∧
    ((t < z ∧ antipode n t < z) ↔ t % n < z - n) := by
  have hn : 0 < n := by omega
  have hm : t % n < n := Nat.mod_lt t hn
  obtain ⟨hmin, hmax⟩ := antipode_offsets ht
  constructor
  · rw [← min_lt_iff, hmin]
    exact ⟨fun h => lt_min h hm, fun h => lt_of_lt_of_le h (min_le_left ..)⟩
  · rw [← max_lt_iff, hmax]
    omega

#print axioms antipode_offsets
#print axioms antipode_zero_arc

end Mathproofs.MatrixExponent.Batcher


namespace Mathproofs.MatrixExponent.Batcher

theorem antipode_mod {n t : ℕ} (ht : t < n + n) :
    (t + n) % (n + n) = antipode n t := by
  by_cases h : t < n
  · have hh : t + n < n + n := by omega
    simp [antipode, h, Nat.mod_eq_of_lt hh]
  · have hh : n + n ≤ t + n := by omega
    have hrem : (t + n) - (n + n) < n + n := by omega
    rw [Nat.mod_eq_sub_mod hh, Nat.mod_eq_of_lt hrem]
    simp [antipode, h]; omega

/-- The first antipodal comparator layer preserves cyclic intervals in both
halves. A true membership predicate denotes that the wire carries Boolean zero. -/
theorem split_cyclic_zero_arc (n offset z i : ℕ) (hn : 0 < n) :
    ((((i + offset) % (n+n) < z) ∨ ((i + n + offset) % (n+n) < z)) ↔
      (i + offset) % n < min z n) ∧
    ((((i + offset) % (n+n) < z) ∧ ((i + n + offset) % (n+n) < z)) ↔
      (i + offset) % n < z - n) := by
  have hpos : 0 < n+n := by omega
  have hstep : (i + n + offset) % (n+n) =
      antipode n ((i + offset) % (n+n)) := by
    rw [show i + n + offset = (i + offset) + n by omega, Nat.add_mod,
      Nat.mod_eq_of_lt (show n < n+n by omega), antipode_mod (Nat.mod_lt _ hpos)]
  have hn_dvd : n ∣ n+n := ⟨2, by omega⟩
  have hred : ((i + offset) % (n+n)) % n = (i + offset) % n :=
    Nat.mod_mod_of_dvd _ hn_dvd
  rw [hstep, ← hred]
  exact antipode_zero_arc (Nat.mod_lt _ hpos)

#print axioms antipode_mod
#print axioms split_cyclic_zero_arc

/-- Sequential execution respects list concatenation. -/
theorem execute_append {α : Type*} [LinearOrder α] (p q : List Comparator)
    (x : ℕ → α) : execute (p ++ q) x = execute q (execute p x) := by
  simp [execute, List.foldl_append]

theorem execute_singleton {α : Type*} [LinearOrder α] (c : Comparator)
    (x : ℕ → α) : execute [c] x = c.run x := rfl

/-- A schedule leaves every unwired coordinate untouched. -/
theorem execute_keeps {α : Type*} [LinearOrder α] (cs : List Comparator)
    (x : ℕ → α) (i : ℕ)
    (h : ∀ c ∈ cs, i ≠ c.left ∧ i ≠ c.right) : execute cs x i = x i := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
      change execute cs (c.run x) i = x i
      rw [ih _ (fun d hd => h d (List.mem_cons_of_mem c hd))]
      have hc := h c (by simp)
      simp [Comparator.run, hc.1, hc.2]

/-- Translating both comparator wires translates the action on those wires. -/
theorem Comparator.shift_run_at {α : Type*} [LinearOrder α]
    (c : Comparator) (d : ℕ) (x : ℕ → α) (i : ℕ) :
    (c.shift d).run x (i + d) = c.run (fun j => x (j + d)) i := by
  simp [Comparator.shift, Comparator.run]; rfl

theorem execute_shift_at {α : Type*} [LinearOrder α]
    (cs : List Comparator) (d : ℕ) (x : ℕ → α) (i : ℕ) :
    execute (cs.map (Comparator.shift d)) x (i + d) =
      execute cs (fun j => x (j + d)) i := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
      change execute (cs.map (Comparator.shift d)) ((c.shift d).run x) (i + d) =
        execute cs (c.run (fun j => x (j + d))) i
      rw [ih]
      congr 1
      funext j
      exact c.shift_run_at d x j

theorem execute_keeps_above {α : Type*} [LinearOrder α]
    {cs : List Comparator} {n i : ℕ} (x : ℕ → α) (hi : n ≤ i)
    (h : ∀ c ∈ cs, Bounded n c) : execute cs x i = x i := by
  apply execute_keeps
  intro c hc
  have hb := h c hc
  unfold Bounded at hb
  exact ⟨by omega, by omega⟩

theorem execute_shift_keeps_below {α : Type*} [LinearOrder α]
    (cs : List Comparator) {d i : ℕ} (x : ℕ → α) (hi : i < d) :
    execute (cs.map (Comparator.shift d)) x i = x i := by
  apply execute_keeps
  intro c hc
  rcases List.mem_map.mp hc with ⟨a, ha, rfl⟩
  simp only [Comparator.shift]
  omega

/-- The prefix of the antipodal compare layer contains the first m disjoint pairs. -/
def layerPrefix (n m : ℕ) (asc : Bool) : List Comparator :=
  (List.range m).map fun i => ⟨i, i + n, asc⟩

theorem layerPrefix_slice {α : Type*} [LinearOrder α]
    (n m : ℕ) (hm : m ≤ n) (asc : Bool) (x : ℕ → α) (i : ℕ) (hi : i < n) :
    execute (layerPrefix n m asc) x i =
      (if i < m then if asc then min (x i) (x (i+n)) else max (x i) (x (i+n)) else x i) ∧
    execute (layerPrefix n m asc) x (i+n) =
      (if i < m then if asc then max (x i) (x (i+n)) else min (x i) (x (i+n)) else x (i+n)) := by
  induction m generalizing i with
  | zero => simp [layerPrefix, execute]
  | succ m ih =>
      have hmn : m < n := by omega
      have h := ih (by omega) i hi
      have hmid := ih (by omega) m hmn
      simp only [lt_self_iff_false, ite_false] at hmid
      have hs : layerPrefix n (m+1) asc = layerPrefix n m asc ++ [⟨m,m+n,asc⟩] := by
        simp [layerPrefix, List.range_succ]
      rw [hs, execute_append]
      by_cases he : i = m
      · subst i
        simp [execute_singleton, Comparator.run, hmid.1, hmid.2, show n ≠ 0 by omega]
      · have hen : i+n ≠ m+n := by omega
        have hi1 : i ≠ m+n := by omega
        have hi2 : i+n ≠ m := by omega
        have hlt : (i < m+1) ↔ i < m := by omega
        simpa [execute, Comparator.run, he, hen, hi1, hi2, hlt] using h

theorem execute_merge_succ {α : Type*} [LinearOrder α]
    (w : ℕ) (asc : Bool) (x : ℕ → α) :
    execute (merge (w+1) asc) x =
      execute ((merge w asc).map (Comparator.shift (2^w)))
        (execute (merge w asc) (execute (layerPrefix (2^w) (2^w) asc) x)) := by
  simp [merge, layerPrefix, execute_append]

#print axioms execute_shift_at
#print axioms execute_keeps_above
#print axioms layerPrefix_slice
#print axioms execute_merge_succ


/-- The scheduled antipodal comparison sends a cyclic Boolean zero arc to
two cyclic arcs on the half-width blocks. -/
theorem execute_layer_split_zero_arc (n offset z : ℕ) (hn : 0 < n)
    (asc : Bool) (x : ℕ → Bool)
    (hx : ∀ i < n+n, x i = false ↔ (i+offset) % (n+n) < z)
    (i : ℕ) (hi : i < n) :
    (execute (layerPrefix n n asc) x i = false ↔
       (i+offset) % n < (if asc then min z n else z-n)) ∧
    (execute (layerPrefix n n asc) x (i+n) = false ↔
       (i+offset) % n < (if asc then z-n else min z n)) := by
  have hs := layerPrefix_slice n n le_rfl asc x i hi
  have h0 := hx i (by omega)
  have h1 := hx (i+n) (by omega)
  have hp := split_cyclic_zero_arc n offset z i hn
  have hmin : min (x i) (x (i+n)) = false ↔ x i = false ∨ x (i+n) = false := by
    cases x i <;> cases x (i+n) <;> decide
  have hmax : max (x i) (x (i+n)) = false ↔ x i = false ∧ x (i+n) = false := by
    cases x i <;> cases x (i+n) <;> decide
  simp only [hs.1, hs.2, ite_eq_left hi]
  cases asc
  · change (max (x i) (x (i+n)) = false ↔ (i+offset) % n < z-n) ∧
      (min (x i) (x (i+n)) = false ↔ (i+offset) % n < min z n)
    rw [hmax, hmin, h0, h1]
    exact ⟨hp.2, hp.1⟩
  · change (min (x i) (x (i+n)) = false ↔ (i+offset) % n < min z n) ∧
      (max (x i) (x (i+n)) = false ↔ (i+offset) % n < z-n)
    rw [hmin, hmax, h0, h1]
    exact hp

#print axioms execute_layer_split_zero_arc

end Mathproofs.MatrixExponent.Batcher



namespace Mathproofs.MatrixExponent.Batcher

def CyclicZeros (n : ℕ) (x : ℕ → Bool) : Prop :=
  ∃ offset z, ∀ i < n, x i = false ↔ (i+offset) % n < z

def SortedDir (n : ℕ) (asc : Bool) (x : ℕ → Bool) : Prop :=
  ∀ i j, i ≤ j → j < n → if asc then x i ≤ x j else x j ≤ x i

theorem execute_constant_prefix {cs : List Comparator} {n : ℕ}
    (hcs : ∀ c ∈ cs, Bounded n c) (x : ℕ → Bool) (b : Bool)
    (hx : ∀ i < n, x i = b) (i : ℕ) (hi : i < n) : execute cs x i = b := by
  induction cs generalizing x with
  | nil => exact hx i hi
  | cons c cs ih =>
    change execute cs (c.run x) i = b
    apply ih (fun a ha => hcs a (List.mem_cons_of_mem c ha)) _ ?_
    intro j hj
    have hc := hcs c (by simp)
    simp [Comparator.run, hx _ (hc.1.trans hc.2), hx _ hc.2, hx _ hj]

theorem execute_merge_bool_sorted (w : ℕ) (asc : Bool) (x : ℕ → Bool)
    (hx : CyclicZeros (2^w) x) : SortedDir (2^w) asc (execute (merge w asc) x) := by
  induction w generalizing x with
  | zero =>
    intro i j hij hj
    have he : i = j := by simp at hj; omega
    subst j
    cases asc <;> simp
  | succ w ih =>
    let n : ℕ := 2^w
    have hn : 0 < n := by dsimp [n]; positivity
    have hn2 : 2^(w+1) = n+n := by rw [pow_succ, Nat.mul_two]
    rw [hn2] at hx ⊢
    obtain ⟨off,z,hz⟩ := hx
    let y := execute (layerPrefix n n asc) x
    let L := execute (merge w asc) y
    let R := execute (merge w asc) (fun i => y (i+n))
    let u := execute ((merge w asc).map (Comparator.shift n)) L
    have hsplit (i : ℕ) (hi : i < n) := execute_layer_split_zero_arc n off z hn asc x hz i hi
    have hL := ih y ⟨off, _, fun i hi => (hsplit i hi).1⟩
    have hR := ih (fun i => y (i+n)) ⟨off, _, fun i hi => (hsplit i hi).2⟩
    have huL (i : ℕ) (hi : i < n) : u i = L i := execute_shift_keeps_below _ _ hi
    have huR (i : ℕ) : u (i+n) = R i := by
      dsimp only [u, R]
      rw [execute_shift_at]
      congr 1
      funext j
      exact execute_keeps_above y (by omega : n ≤ j+n) (merge_bounded w asc)
    rw [execute_merge_succ]
    change SortedDir (n+n) asc u
    intro i j hij hj
    by_cases hjn : j < n
    · rw [huL i (by omega), huL j hjn]
      exact hL i j hij hjn
    by_cases hin : i < n
    · rw [huL i hin, show j = j-n+n by omega, huR]
      have hj' : j-n < n := by omega
      by_cases hzn : z ≤ n
      · have hz0 : z-n = 0 := by omega
        cases asc
        · have htop (k : ℕ) (hk : k < n) : y k = true := by
            have h := (hsplit k hk).1
            change y k = false ↔ (k+off)%n < z-n at h
            cases hval : y k <;> simp_all
          have hl : L i = true := execute_constant_prefix (merge_bounded w false) y true htop i hin
          simp [hl]
        · have htop (k : ℕ) (hk : k < n) : y (k+n) = true := by
            have h := (hsplit k hk).2
            change y (k+n) = false ↔ (k+off)%n < z-n at h
            cases hval : y (k+n) <;> simp_all
          have hr : R (j-n) = true := execute_constant_prefix (merge_bounded w true) _ true htop _ hj'
          simp [hr]
      · have hmin : min z n = n := min_eq_right (by omega)
        cases asc
        · have hbot (k : ℕ) (hk : k < n) : y (k+n) = false := by
            have h := (hsplit k hk).2
            change y (k+n) = false ↔ (k+off)%n < min z n at h
            exact h.mpr (by rw [hmin]; exact Nat.mod_lt _ hn)
          have hr : R (j-n) = false := execute_constant_prefix (merge_bounded w false) _ false hbot _ hj'
          simp [hr]
        · have hbot (k : ℕ) (hk : k < n) : y k = false := by
            have h := (hsplit k hk).1
            change y k = false ↔ (k+off)%n < min z n at h
            exact h.mpr (by rw [hmin]; exact Nat.mod_lt _ hn)
          have hl : L i = false := execute_constant_prefix (merge_bounded w true) y false hbot i hin
          simp [hl]
    · have hi' : i = i-n+n := by omega
      have hj' : j = j-n+n := by omega
      have hia : u i = R (i-n) := (congrArg u hi').trans (huR _)
      have hja : u j = R (j-n) := (congrArg u hj').trans (huR _)
      rw [hia, hja]
      exact hR (i-n) (j-n) (by omega) (by omega)

#print axioms execute_merge_bool_sorted

end Mathproofs.MatrixExponent.Batcher


namespace Mathproofs.MatrixExponent.Batcher

theorem ascending_bool_cut {n : ℕ} {x : ℕ → Bool} (hs : SortedDir n true x) :
    ∃ z ≤ n, ∀ i < n, x i = false ↔ i < z := by
  classical
  by_cases he : ∃ i, i < n ∧ x i = true
  · refine ⟨Nat.find he, (Nat.find_spec he).1.le, ?_⟩
    intro i hi
    constructor
    · intro hf
      by_contra ht
      have hm := hs (Nat.find he) i (by omega) hi
      rw [(Nat.find_spec he).2, hf] at hm
      exact (by decide : ¬ (true : Bool) ≤ false) hm
    · intro hj
      cases hxi : x i
      · rfl
      · exact False.elim (Nat.find_min he hj ⟨hi, hxi⟩)
  · refine ⟨n, le_rfl, fun i hi => ⟨fun _ => hi, fun _ => ?_⟩⟩
    cases hxi : x i
    · rfl
    · exact False.elim (he ⟨i, hi, hxi⟩)

theorem descending_bool_cut {n : ℕ} {x : ℕ → Bool} (hs : SortedDir n false x) :
    ∃ z ≤ n, ∀ i < n, x i = false ↔ z ≤ i := by
  classical
  by_cases he : ∃ i, i < n ∧ x i = false
  · refine ⟨Nat.find he, (Nat.find_spec he).1.le, ?_⟩
    intro i hi
    constructor
    · intro hf
      exact Nat.find_min' he ⟨hi, hf⟩
    · intro hle
      have hm := hs (Nat.find he) i hle hi
      rw [(Nat.find_spec he).2] at hm
      cases hxi : x i
      · rfl
      · rw [hxi] at hm
        exact False.elim ((by decide : ¬ (true : Bool) ≤ false) hm)
  · exact ⟨n, le_rfl, fun i hi => ⟨fun hf => False.elim (he ⟨i, hi, hf⟩),
      fun hn => False.elim (Nat.not_le_of_lt hi hn)⟩⟩

theorem opposite_halves_cyclic_zeros {n : ℕ} {x : ℕ → Bool}
    (hL : SortedDir n true x) (hR : SortedDir n false (fun i => x (i+n))) :
    CyclicZeros (n+n) x := by
  obtain ⟨z,hz,hzero⟩ := ascending_bool_cut hL
  obtain ⟨t,ht,htail⟩ := descending_bool_cut hR
  refine ⟨n-t, n-t+z, ?_⟩
  intro i hi
  by_cases hl : i < n
  · rw [hzero i hl, Nat.mod_eq_of_lt (by omega : i+(n-t)<n+n)]
    omega
  · have hsplit : i = (i-n)+n := by omega
    have hx : x i = false ↔ t ≤ i-n := (congrArg x hsplit) ▸ htail (i-n) (by omega)
    rw [hx]
    by_cases h : t ≤ i-n
    · have hsum : i+(n-t) = (i-n-t)+(n+n) := by omega
      have hlt : i-n-t < n+n := by omega
      rw [hsum, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hlt]
      omega
    · rw [Nat.mod_eq_of_lt (by omega : i+(n-t)<n+n)]
      omega

theorem execute_sort_bool_sorted (w : ℕ) (asc : Bool) (x : ℕ → Bool) :
    SortedDir (2^w) asc (execute (sort w asc) x) := by
  induction w generalizing asc x with
  | zero =>
    intro i j hij hj
    have he : i=j := by simp at hj; omega
    subst j
    cases asc <;> simp
  | succ w ih =>
    let n : ℕ := 2^w
    let y := execute (sort w true) x
    let z := execute ((sort w false).map (Comparator.shift n)) y
    have hA : SortedDir n true z := by
      intro i j hij hj
      have hzi : z i = y i := execute_shift_keeps_below _ _ (lt_of_le_of_lt hij hj)
      have hzj : z j = y j := execute_shift_keeps_below _ _ hj
      rw [hzi,hzj]
      exact ih true x i j hij hj
    have hB : SortedDir n false (fun i => z (i+n)) := by
      have hz (i : ℕ) : z (i+n) = execute (sort w false) (fun j => y (j+n)) i := by
        exact execute_shift_at _ _ _ _
      intro i j hij hj
      change (if false then z (i+n) ≤ z (j+n) else z (j+n) ≤ z (i+n))
      rw [hz i, hz j]
      exact ih false (fun j => y (j+n)) i j hij hj
    have ha : 2^(w+1) = n+n := by rw [pow_succ, Nat.mul_two]
    rw [sort, execute_append, execute_append]
    exact execute_merge_bool_sorted (w+1) asc z (ha.symm ▸ opposite_halves_cyclic_zeros hA hB)

theorem execute_sort_sorted {α : Type*} [LinearOrder α] (w : ℕ) (x : ℕ → α)
    (i j : ℕ) (hij : i ≤ j) (hj : j < 2^w) : execute (sort w true) x i ≤ execute (sort w true) x j :=
  execute_sorted_of_bools (sort w true) (2^w)
    (fun b i j hij hj => execute_sort_bool_sorted w true b i j hij hj) x i j hij hj

#print axioms opposite_halves_cyclic_zeros
#print axioms execute_sort_bool_sorted
#print axioms execute_sort_sorted

end Mathproofs.MatrixExponent.Batcher
