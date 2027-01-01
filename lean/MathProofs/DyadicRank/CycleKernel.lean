import MathProofs.DyadicRank.Correction

/-! Inclusion and exclusion for closed walks of any length `k`. On a loopless
host a closed walk has no equal neighbors, so its kernel is a loopless
partition of the `k` positions. A list of shapes gives one equation list per
orbit of these partitions under rotation and reflection, with an integer
weight. The signed sum of the kernel tests over all motions does not change
when the walk itself is rotated or reflected (`pattern_turn`). A `Table`
therefore compares it with `2k` times injectivity on one canonical labeling
per orbit, whose entries are the least positions of their blocks, and a
certificate moves every loopless canonical labeling onto a checked one.
`pattern_eq` extends a table to every labeling, and `labeled_eq` turns it into
an exact count of labeled `k`-cycles by restricted walk sums. -/
noncomputable section
namespace DyadicRank.CycleKernel
open Finset Matrix

section
variable (k : ℕ) [NeZero k]

/-- The positions of a closed walk. -/
def idx : List (ZMod k) := (List.range k).map Nat.cast

/-- Rotations `i ↦ j+i` and reflections `i ↦ j-i`. -/
def motions : List (ZMod k × Bool) := (idx k).map (·, false) ++ (idx k).map (·, true)

/-- Orbit representatives as equations between positions, each with an integer weight. -/
abbrev Shapes := List (ℤ × List (ZMod k × ZMod k))

end

variable {k : ℕ} [NeZero k]

theorem mem_idx (i : ZMod k) : i ∈ idx k := by
  simp only [idx, List.mem_map, List.mem_range]
  exact ⟨i.val, ZMod.val_lt i, ZMod.natCast_zmod_val i⟩

omit [NeZero k] in
theorem motions_length : (motions k).length = 2 * k := by
  simp only [motions, idx, List.length_append, List.length_map, List.length_range]
  ring

omit [NeZero k] in
theorem idx_nodup : (idx k).Nodup := by
  refine List.Nodup.map_on (fun a ha b hb e => ?_) List.nodup_range
  rw [List.mem_range] at ha hb
  have h := congrArg ZMod.val e
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

theorem mem_motions (g : ZMod k × Bool) : g ∈ motions k := by
  obtain ⟨j, s⟩ := g
  cases s <;> simp [motions, mem_idx]

omit [NeZero k] in
theorem motions_nodup : (motions k).Nodup := by
  simp only [motions, List.nodup_append]
  refine ⟨idx_nodup.map fun a b h => by simpa using h, idx_nodup.map fun a b h => by simpa using h,
    ?_⟩
  simp

/-- A sum over the list of motions is the sum over all motions. -/
theorem sum_motions {M : Type} [AddCommMonoid M] (F : ZMod k × Bool → M) :
    ((motions k).map F).sum = ∑ g, F g := by
  rw [← List.sum_toFinset F motions_nodup]
  apply sum_congr _ fun _ _ => rfl
  ext g
  simp [mem_motions]

/-! Rotations and reflections invert and compose. -/

/-- The inverse of a rotation or reflection. -/
def back (g : ZMod k × Bool) : ZMod k × Bool := if g.2 then g else (-g.1, false)

omit [NeZero k] in
theorem back_turn (g : ZMod k × Bool) (i : ZMod k) :
    Necklace.turn (back g) (Necklace.turn g i) = i := by
  obtain ⟨j, s⟩ := g
  cases s <;> simp [back, Necklace.turn]

omit [NeZero k] in
theorem turn_back (g : ZMod k × Bool) (i : ZMod k) :
    Necklace.turn g (Necklace.turn (back g) i) = i := by
  obtain ⟨j, s⟩ := g
  cases s <;> simp [back, Necklace.turn]

/-- The composite of two motions. -/
def mul (h g : ZMod k × Bool) : ZMod k × Bool :=
  (if h.2 then h.1 - g.1 else h.1 + g.1, xor h.2 g.2)

omit [NeZero k] in
theorem turn_mul (h g : ZMod k × Bool) (i : ZMod k) :
    Necklace.turn (mul h g) i = Necklace.turn h (Necklace.turn g i) := by
  obtain ⟨a, s⟩ := h
  obtain ⟨b, t⟩ := g
  cases s <;> cases t <;> simp [mul, Necklace.turn] <;> ring

omit [NeZero k] in
theorem mul_back (h g : ZMod k × Bool) : mul (back h) (mul h g) = g := by
  obtain ⟨a, s⟩ := h
  obtain ⟨b, t⟩ := g
  cases s <;> cases t <;> simp [mul, back]

omit [NeZero k] in
theorem back_mul (h g : ZMod k × Bool) : mul h (mul (back h) g) = g := by
  obtain ⟨a, s⟩ := h
  obtain ⟨b, t⟩ := g
  cases s <;> cases t <;> simp [mul, back]

/-- Composing with a fixed motion permutes the motions. -/
def left (h : ZMod k × Bool) : (ZMod k × Bool) ≃ (ZMod k × Bool) where
  toFun := mul h
  invFun := mul (back h)
  left_inv := mul_back h
  right_inv := back_mul h

section
variable {α : Type} [DecidableEq α]

/-- All the listed equations between positions hold. -/
def holds (x : ZMod k → α) (cs : List (ZMod k × ZMod k)) : Bool :=
  cs.all fun c => x c.1 = x c.2

/-- The signed sum of kernel tests over all motions and shapes. -/
def pattern (S : Shapes k) (x : ZMod k → α) : ℤ :=
  ((motions k).map fun g => (S.map fun s =>
    if holds (x ∘ Necklace.turn g) s.2 then s.1 else 0).sum).sum

/-- Neighboring positions carry different values. -/
def loopless (x : ZMod k → α) : Bool := (idx k).all fun i => x i ≠ x (i+1)

/-- All positions carry different values. -/
def distinct (x : ZMod k → α) : Bool :=
  (idx k).all fun i => (idx k).all fun j => x i = x j → i = j

theorem loopless_iff (x : ZMod k → α) : loopless x = true ↔ ∀ i, x i ≠ x (i+1) := by
  simp [loopless, mem_idx]

theorem distinct_iff (x : ZMod k → α) : distinct x = true ↔ Function.Injective x := by
  simp only [distinct, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h a b => h a (mem_idx a) b (mem_idx b), fun h a _ b _ => @h a b⟩

/-- The kernel tests summed over all motions do not change under a motion of the walk. -/
theorem pattern_turn (S : Shapes k) (x : ZMod k → α) (h : ZMod k × Bool) :
    pattern S (x ∘ Necklace.turn h) = pattern S x := by
  unfold pattern
  rw [sum_motions, sum_motions]
  refine Fintype.sum_equiv (left h) _ _ fun g => ?_
  have e : (x ∘ Necklace.turn h) ∘ Necklace.turn g = x ∘ Necklace.turn (mul h g) := by
    funext i
    simp [turn_mul]
  rw [e]
  rfl

omit [NeZero k] [DecidableEq α] in
theorem loopless_turn (x : ZMod k → α) (hx : ∀ i, x i ≠ x (i+1)) (h : ZMod k × Bool)
    (i : ZMod k) : (x ∘ Necklace.turn h) i ≠ (x ∘ Necklace.turn h) (i+1) := by
  obtain ⟨j, s⟩ := h
  cases s
  · simpa [Necklace.turn, add_assoc] using hx (j + i)
  · have e := hx (j - i - 1)
    rw [show j - i - 1 + 1 = j - i by ring] at e
    simp only [Function.comp_apply, Necklace.turn, ↓reduceIte]
    rw [show j - (i+1) = j - i - 1 by ring]
    exact fun f => e f.symm

theorem distinct_turn (x : ZMod k → α) (h : ZMod k × Bool) :
    distinct (x ∘ Necklace.turn h) = distinct x := by
  rw [Bool.eq_iff_iff, distinct_iff, distinct_iff]
  exact Function.Injective.of_comp_iff' x
    ⟨Function.LeftInverse.injective (back_turn h), Function.RightInverse.surjective (turn_back h)⟩

end

/-- Lists in which every entry is the least position holding the same entry: the entry
at position n is n itself or an earlier entry that equals its own position. -/
def canon : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (canon n).flatMap fun l =>
      ((List.range (n+1)).filter fun v => v == n || l.getD v 0 == v).map fun v => l ++ [v]

theorem mem_canon : ∀ {n : ℕ} {l : List ℕ}, l.length = n →
    (∀ i (h : i < l.length), l[i] ≤ i ∧ l.getD l[i] 0 = l[i]) → l ∈ canon n
  | 0, l, hl, _ => by
    rw [List.eq_nil_of_length_eq_zero hl]
    exact List.mem_singleton_self _
  | n+1, l, hl, hs => by
    have hp : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hd : l.dropLast.length = n := by simp [hl]
    have ht : ∀ i (h : i < l.dropLast.length), l.dropLast[i] = l[i]'(by simp at h; omega) :=
      fun i h => List.getElem_dropLast ..
    have hg : ∀ j, j < n → l.dropLast.getD j 0 = l.getD j 0 := by
      intro j hj
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      exact ht j (by omega)
    simp only [canon, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
    refine ⟨l.dropLast, mem_canon hd fun i h => ?_, l.getLast hp, ⟨?_, ?_⟩,
      List.dropLast_append_getLast hp⟩
    · rw [ht i h]
      have hi : i < l.length := by omega
      obtain ⟨h1, h2⟩ := hs i hi
      exact ⟨h1, (hg _ (by omega)).trans h2⟩
    · have := (hs (l.length - 1) (by omega)).1
      rw [List.getLast_eq_getElem]
      omega
    · obtain ⟨h1, h2⟩ := hs (l.length - 1) (by omega)
      rw [List.getLast_eq_getElem]
      by_cases hv : l[l.length - 1] = n
      · simp [hv]
      · rw [hg _ (by omega), h2]
        simp

/-- Read a list as a labeling of the positions. -/
def ofList (l : List ℕ) : ZMod k → Fin k :=
  fun i => ⟨l.getD i.val 0 % k, Nat.mod_lt _ (NeZero.pos k)⟩

/-- The list of least positions of a labeling. -/
def firsts (y : ZMod k → Fin k) : List ℕ := (List.range k).map fun j : ℕ => (y (j : ZMod k) : ℕ)

theorem firsts_getD (y : ZMod k → Fin k) (i : ZMod k) : (firsts y).getD i.val 0 = y i := by
  have h := ZMod.val_lt i
  simp [firsts, h]

theorem ofList_firsts (y : ZMod k → Fin k) : ofList (firsts y) = y := by
  funext i
  apply Fin.ext
  simp only [ofList, firsts_getD]
  exact Nat.mod_eq_of_lt (y i).isLt

theorem canon_mem (y : ZMod k → Fin k) (hy : ∀ i : ZMod k, (y i : ℕ) ≤ i.val)
    (hf : ∀ i : ZMod k, y ((y i : ℕ) : ZMod k) = y i) : firsts y ∈ canon k := by
  apply mem_canon (by simp [firsts])
  intro i h
  have hi : i < k := by simpa [firsts] using h
  have hv : ((i : ZMod k)).val = i := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi]
  have he : (firsts y)[i] = (y (i : ZMod k) : ℕ) := by simp [firsts]
  rw [he]
  refine ⟨?_, ?_⟩
  · have := hy (i : ZMod k)
    rwa [hv] at this
  have hw : (((y (i : ZMod k) : ℕ) : ZMod k)).val = (y (i : ZMod k) : ℕ) := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (y _).isLt]
  rw [← hw, firsts_getD, hf, hw]

/-- A list read after a motion of the positions. -/
def act (h : ZMod k × Bool) (l : List ℕ) : List ℕ :=
  (List.range k).map fun i : ℕ => l.getD (Necklace.turn h (i : ZMod k)).val 0

theorem ofList_act (h : ZMod k × Bool) (l : List ℕ) :
    ofList (act h l) = ofList l ∘ Necklace.turn h := by
  funext i
  apply Fin.ext
  have hi : i.val < (List.range k).length := by simpa using ZMod.val_lt i
  simp only [ofList, act, Function.comp_apply]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range,
    ZMod.natCast_zmod_val]

variable (k) in
/-- The least position whose entry agrees with that at `i`. -/
def first (l : List ℕ) (i : ℕ) : ℕ :=
  ((List.range k).find? fun j => l.getD j 0 % k == l.getD i 0 % k).getD 0

omit [NeZero k] in
theorem first_spec (l : List ℕ) {i : ℕ} (hi : i < k) :
    first k l i < k ∧ l.getD (first k l i) 0 % k = l.getD i 0 % k := by
  unfold first
  cases hf : (List.range k).find? fun j => l.getD j 0 % k == l.getD i 0 % k with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf i (List.mem_range.mpr hi))
  | some m =>
    have hm := List.find?_some hf
    simp only [beq_iff_eq] at hm
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hf), hm⟩

variable (k) in
/-- Each entry replaced by the least position with an agreeing entry. -/
def least (l : List ℕ) : List ℕ := (List.range k).map (first k l)

theorem least_eq (l : List ℕ) (a b : ZMod k) :
    ofList (least k l) a = ofList (least k l) b ↔ ofList l a = ofList l b := by
  have hg : ∀ c : ZMod k, (least k l).getD c.val 0 = first k l c.val := fun c => by
    simp [least, ZMod.val_lt c]
  simp only [ofList, Fin.mk.injEq, hg]
  obtain ⟨ha, ha'⟩ := first_spec l (ZMod.val_lt a)
  obtain ⟨hb, hb'⟩ := first_spec l (ZMod.val_lt b)
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  constructor
  · intro e
    rw [← ha', ← hb', e]
  · intro e
    unfold first
    rw [e]

/-- The kernel identity for one labeling. -/
def check (S : Shapes k) (y : ZMod k → Fin k) : Bool :=
  !loopless y || pattern S y == if distinct y then 2 * (k : ℤ) else 0

/-- Each loopless list in the second argument, read after the motion of its certificate and
relabeled by least positions, is the indexed entry of `R`. -/
def covers (R : List (List ℕ)) : List (List ℕ) → List ((ZMod k × Bool) × ℕ) → Bool
  | [], _ => true
  | l :: L, C =>
    if loopless (ofList (k := k) l) then
      match C with
      | [] => false
      | c :: C => (decide (c.2 < R.length) && least k (act c.1 l) == R.getD c.2 []) &&
          covers R L C
    else covers R L C

theorem covers_spec (R : List (List ℕ)) :
    ∀ (L : List (List ℕ)) (C : List ((ZMod k × Bool) × ℕ)), covers R L C = true →
      ∀ l ∈ L, loopless (ofList (k := k) l) = true → ∃ h : ZMod k × Bool, least k (act h l) ∈ R
  | [], _, _, l, hl, _ => absurd hl List.not_mem_nil
  | l' :: L, C, hc, l, hl, hp => by
    unfold covers at hc
    split at hc
    · match C, hc with
      | c :: C, hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        rcases List.mem_cons.mp hl with rfl | hl
        · refine ⟨c.1, ?_⟩
          rw [hc.1.2, List.getD_eq_getElem _ _ hc.1.1]
          exact List.getElem_mem hc.1.1
        · exact covers_spec R L C hc.2 l hl hp
    · rcases List.mem_cons.mp hl with rfl | hl
      · contradiction
      · exact covers_spec R L C hc l hl hp

/-- The kernel identity checked on the labelings `R`, and a certificate moving every loopless
canonical labeling onto one of them. -/
structure Table (S : Shapes k) (R : List (List ℕ)) (C : List ((ZMod k × Bool) × ℕ)) : Prop where
  checked : R.all (fun r => check S (ofList r)) = true
  covered : covers R (canon k) C = true

section
variable {α β : Type} [DecidableEq α] [DecidableEq β]

omit [NeZero k] in
theorem holds_congr {x : ZMod k → α} {y : ZMod k → β} (h : ∀ i j, x i = x j ↔ y i = y j)
    (cs : List (ZMod k × ZMod k)) : holds x cs = holds y cs := by
  unfold holds
  congr 1
  funext c
  exact decide_eq_decide.mpr (h _ _)

omit [NeZero k] in
theorem congr_eq (S : Shapes k) {x : ZMod k → α} {y : ZMod k → β}
    (h : ∀ i j, x i = x j ↔ y i = y j) :
    pattern S x = pattern S y ∧ loopless x = loopless y ∧ distinct x = distinct y := by
  refine ⟨?_, ?_, ?_⟩
  · unfold pattern
    congr 1
    apply List.map_congr_left
    intro g _
    congr 1
    apply List.map_congr_left
    intro s _
    rw [holds_congr (x := x ∘ Necklace.turn g) (y := y ∘ Necklace.turn g) (fun i j => h _ _)]
  all_goals simp only [loopless, distinct, ne_eq, h]

/-- The least position with the same value. -/
def label (x : ZMod k → α) (i : ZMod k) : Fin k :=
  ⟨Nat.find (⟨i.val, by rw [ZMod.natCast_zmod_val]⟩ : ∃ n : ℕ, x n = x i),
    lt_of_le_of_lt (Nat.find_min' _ (by rw [ZMod.natCast_zmod_val])) (ZMod.val_lt i)⟩

theorem label_spec (x : ZMod k → α) (i : ZMod k) : x ((label x i : ℕ) : ZMod k) = x i :=
  Nat.find_spec (p := fun n : ℕ => x n = x i) _

theorem label_le (x : ZMod k → α) (i : ZMod k) : (label x i : ℕ) ≤ i.val :=
  Nat.find_min' (p := fun n : ℕ => x n = x i) _ (by rw [ZMod.natCast_zmod_val])

theorem label_eq (x : ZMod k → α) (i j : ZMod k) : x i = x j ↔ label x i = label x j := by
  constructor
  · intro h
    apply Fin.ext
    apply le_antisymm
    · exact Nat.find_min' (p := fun n : ℕ => x n = x i) _ ((label_spec x j).trans h.symm)
    · exact Nat.find_min' (p := fun n : ℕ => x n = x j) _ ((label_spec x i).trans h)
  · intro h
    rw [← label_spec x i, ← label_spec x j, h]

theorem label_fix (x : ZMod k → α) (i : ZMod k) :
    label x ((label x i : ℕ) : ZMod k) = label x i :=
  (label_eq x _ _).mp (label_spec x i)

/-- A table gives the kernel identity for every walk without equal neighbors. -/
theorem pattern_eq (S : Shapes k) {R : List (List ℕ)} {C : List ((ZMod k × Bool) × ℕ)}
    (hT : Table S R C) (x : ZMod k → α) (hx : ∀ i, x i ≠ x (i+1)) :
    pattern S x = if Function.Injective x then 2 * (k : ℤ) else 0 := by
  obtain ⟨-, hl, -⟩ := congr_eq S (label_eq x)
  have hm := canon_mem (label x) (label_le x) (label_fix x)
  have hll : loopless (ofList (k := k) (firsts (label x))) = true := by
    rw [ofList_firsts, ← hl]
    exact (loopless_iff x).mpr hx
  obtain ⟨h, hr⟩ := covers_spec R _ C hT.covered _ hm hll
  have ht := List.all_eq_true.mp hT.checked _ hr
  have hq : ∀ i j, ofList (least k (act h (firsts (label x)))) i =
      ofList (least k (act h (firsts (label x)))) j ↔
        (x ∘ Necklace.turn h) i = (x ∘ Necklace.turn h) j := by
    intro i j
    rw [least_eq, ofList_act, ofList_firsts]
    simp only [Function.comp_apply]
    exact (label_eq x _ _).symm
  obtain ⟨hp', hl', hd'⟩ := congr_eq S hq
  have hlx : loopless (x ∘ Necklace.turn h) = true := (loopless_iff _).mpr (loopless_turn x hx h)
  rw [check, hl', hlx, hp', hd', pattern_turn, distinct_turn] at ht
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at ht
  rw [ht]
  exact if_congr (distinct_iff x) rfl rfl

end

section
variable {V : Type}

/-- Relabel a closed walk by a rotation or reflection. -/
def relabel (g : ZMod k × Bool) : (ZMod k → V) ≃ (ZMod k → V) where
  toFun x := x ∘ Necklace.turn g
  invFun y := y ∘ Necklace.turn (back g)
  left_inv x := by funext i; simp [turn_back]
  right_inv y := by funext i; simp [back_turn]

/-- The weight of a closed walk. -/
def walk (A : Mat V) (x : ZMod k → V) : ℚ := ∏ i, A (x i) (x (i+1))

theorem walk_turn (A : Mat V) (hA : ∀ a b, A b a = A a b) (x : ZMod k → V)
    (g : ZMod k × Bool) : walk A (relabel g x) = walk A x := by
  obtain ⟨j, s⟩ := g
  cases s
  · refine Fintype.prod_equiv (Equiv.addLeft j) _ _ (fun i => ?_)
    simp [relabel, Necklace.turn, add_assoc]
  · refine Fintype.prod_equiv (Equiv.subLeft (j-1)) _ _ (fun i => ?_)
    simp only [relabel, Equiv.coe_fn_mk, Function.comp_apply, Necklace.turn, ↓reduceIte,
      Equiv.subLeft_apply]
    rw [show j - (i+1) = j - 1 - i by ring, show j - 1 - i + 1 = j - i by ring]
    exact hA _ _

variable [Fintype V]

theorem sum_list {β : Type} (L : List β) (φ : (ZMod k → V) → β → ℚ) :
    ∑ x, (L.map (φ x)).sum = (L.map fun b => ∑ x, φ x b).sum := by
  induction L with
  | nil => simp
  | cons b L ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

variable [DecidableEq V]

/-- The walk sum restricted by a list of equations between positions. -/
def hom (A : Mat V) (cs : List (ZMod k × ZMod k)) : ℚ :=
  ∑ x : ZMod k → V, if holds x cs then walk A x else 0

theorem motion_sum (A : Mat V) (hA : ∀ a b, A b a = A a b) (cs : List (ZMod k × ZMod k))
    (g : ZMod k × Bool) :
    ∑ x : ZMod k → V, (if holds (x ∘ Necklace.turn g) cs then walk A x else 0) = hom A cs :=
  Fintype.sum_equiv (relabel g) _ _ fun x => by
    rw [walk_turn A hA]
    rfl

theorem pattern_sum (S : Shapes k) (A : Mat V) (hA : ∀ a b, A b a = A a b) :
    ∑ x : ZMod k → V, walk A x * pattern S x =
      2 * k * (S.map fun s => (s.1 : ℚ) * hom A s.2).sum := by
  have hx : ∀ x : ZMod k → V, walk A x * pattern S x =
      ((motions k).map fun g => (S.map fun s =>
        (s.1 : ℚ) * if holds (x ∘ Necklace.turn g) s.2 then walk A x else 0).sum).sum := by
    intro x
    rw [pattern, Int.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro g _
    rw [Function.comp_apply, Int.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro s _
    simp only [Function.comp_apply]
    split_ifs <;> simp [mul_comm]
  simp only [hx, sum_list, ← mul_sum, motion_sum A hA]
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul, motions_length]
  push_cast
  ring

/-- The labeled cycles are the injective closed walks. -/
theorem labeled_sum (N : V → List V) :
    ((Necklace.labeled k N).card : ℚ) =
      ∑ x : ZMod k → V, if Function.Injective x then walk (Four.adjacency N) x else 0 := by
  have he : ((Necklace.labeled k N).card : ℚ) =
      ∑ x, if x ∈ Necklace.labeled k N then (1:ℚ) else 0 := by simp
  rw [he]
  apply sum_congr rfl
  intro x _
  simp only [Necklace.labeled_iff, walk, Four.adjacency, adj, of_apply, List.mem_toFinset,
    prod_boole, mem_univ, true_implies]
  by_cases hi : Function.Injective x <;> simp [hi]

omit [Fintype V] in
theorem scaled (S : Shapes k) {R : List (List ℕ)} {C : List ((ZMod k × Bool) × ℕ)}
    (hT : Table S R C) (N : V → List V) (hn : ∀ a, a ∉ N a)
    (x : ZMod k → V) :
    2 * k * (if Function.Injective x then walk (Four.adjacency N) x else 0) =
      walk (Four.adjacency N) x * pattern S x := by
  by_cases hw : walk (Four.adjacency N) x = 0
  · simp [hw]
  have hx : ∀ i, x i ≠ x (i+1) := by
    intro i e
    have h := (prod_ne_zero_iff.mp hw) i (mem_univ _)
    simp only [Four.adjacency, adj, of_apply, List.mem_toFinset, e] at h
    exact h (ite_eq_right (hn _))
  rw [pattern_eq S hT x hx]
  split_ifs <;> push_cast <;> ring

/-- With a table, the labeled cycle count is the signed sum of the restricted walk sums over
the shapes. -/
theorem labeled_eq (S : Shapes k) {R : List (List ℕ)} {C : List ((ZMod k × Bool) × ℕ)}
    (hT : Table S R C) (N : V → List V) (hn : ∀ a, a ∉ N a)
    (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) :
    ((Necklace.labeled k N).card : ℚ) =
      (S.map fun s => (s.1 : ℚ) * hom (Four.adjacency N) s.2).sum := by
  have hA : ∀ a b, Four.adjacency N b a = Four.adjacency N a b := by
    intro a b
    simp only [Four.adjacency, adj, of_apply, List.mem_toFinset, hs a b]
  have h := pattern_sum S (Four.adjacency N) hA
  simp only [← scaled S hT N hn, ← mul_sum, ← labeled_sum] at h
  have hk : (2 * k : ℚ) ≠ 0 := by
    have := NeZero.pos k
    positivity
  exact mul_left_cancel₀ hk h

end

/-! Matrix powers and degrees as nested sums. -/
section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Row sums. -/
def deg (A : Mat V) (a : V) : ℚ := ∑ b, A a b

theorem pow_two_apply (A : Mat V) (a b : V) : (A^2) a b = ∑ c, A a c * A c b := by
  rw [pow_two, mul_apply]

theorem pow_three_apply (A : Mat V) (a b : V) :
    (A^3) a b = ∑ c, ∑ d, A a c * (A c d * A d b) := by
  rw [pow_succ', pow_two]
  simp only [mul_apply, mul_sum]

theorem pow_four_apply (A : Mat V) (a b : V) :
    (A^4) a b = ∑ c, ∑ d, ∑ e, A a c * (A c d * (A d e * A e b)) := by
  rw [pow_succ', mul_apply]
  simp only [pow_three_apply, mul_sum]

theorem trace_three (A : Mat V) : trace (A^3) = ∑ a, ∑ b, ∑ c, A a b * (A b c * A c a) := by
  simp only [trace, diag_apply, pow_three_apply]

end

end DyadicRank.CycleKernel
