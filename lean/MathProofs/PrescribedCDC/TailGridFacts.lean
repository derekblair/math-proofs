import MathProofs.PrescribedCDC.TailGrid
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Intervals

/-!
# What the grid program computes

Entry `z` of a grid is entry `z % 16` of strip `z / 16`. The lemmas
below describe translation, pointwise operations, conjunction of all
entries, the stem pairing and bit-sliced counting, one bit position at
a time.
-/

namespace MarkedTreeCut.FivePalette.Register.Tail
open Finset

def Strip.toList (s : Strip) : List ℕ :=
  [s.c0, s.c1, s.c2, s.c3, s.c4, s.c5, s.c6, s.c7, s.c8, s.c9, s.c10, s.c11, s.c12, s.c13,
    s.c14, s.c15]

def Strip.get (s : Strip) (v : ℕ) : ℕ := s.toList.getD v 0

def Grid.toList (g : Grid) : List Strip :=
  [g.r0, g.r1, g.r2, g.r3, g.r4, g.r5, g.r6, g.r7, g.r8, g.r9, g.r10, g.r11, g.r12, g.r13,
    g.r14, g.r15]

def Grid.row (g : Grid) (u : ℕ) : Strip := g.toList.getD u Strip.zero

def Grid.get (g : Grid) (z : ℕ) : ℕ := (g.row (z / 16)).get (z % 16)

def nib (b0 b1 b2 b3 : Bool) : ℕ := b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat

theorem Strip.x1_get (s : Strip) {v : ℕ} (h : v < 16) :
    (Strip.x1 s).get v = s.get (v ^^^ 1) := by
  cases s
  interval_cases v <;> rfl

theorem Grid.x1_row (g : Grid) {u : ℕ} (h : u < 16) :
    (Grid.x1 g).row u = g.row (u ^^^ 1) := by
  cases g
  interval_cases u <;> rfl

theorem Strip.x2_get (s : Strip) {v : ℕ} (h : v < 16) :
    (Strip.x2 s).get v = s.get (v ^^^ 2) := by
  cases s
  interval_cases v <;> rfl

theorem Grid.x2_row (g : Grid) {u : ℕ} (h : u < 16) :
    (Grid.x2 g).row u = g.row (u ^^^ 2) := by
  cases g
  interval_cases u <;> rfl

theorem Strip.x4_get (s : Strip) {v : ℕ} (h : v < 16) :
    (Strip.x4 s).get v = s.get (v ^^^ 4) := by
  cases s
  interval_cases v <;> rfl

theorem Grid.x4_row (g : Grid) {u : ℕ} (h : u < 16) :
    (Grid.x4 g).row u = g.row (u ^^^ 4) := by
  cases g
  interval_cases u <;> rfl

theorem Strip.x8_get (s : Strip) {v : ℕ} (h : v < 16) :
    (Strip.x8 s).get v = s.get (v ^^^ 8) := by
  cases s
  interval_cases v <;> rfl

theorem Grid.x8_row (g : Grid) {u : ℕ} (h : u < 16) :
    (Grid.x8 g).row u = g.row (u ^^^ 8) := by
  cases g
  interval_cases u <;> rfl

theorem xor_lt16 {a b : ℕ} (ha : a < 16) (hb : b < 16) : a ^^^ b < 16 := by
  have := Nat.xor_lt_two_pow (n := 4) ha hb
  simpa using this

theorem nib_lt (b0 b1 b2 b3 : Bool) : nib b0 b1 b2 b3 < 16 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem Strip.xl_get (b0 b1 b2 b3 : Bool) (s : Strip) {v : ℕ} (h : v < 16) :
    (Strip.xl b0 b1 b2 b3 s).get v = s.get (v ^^^ nib b0 b1 b2 b3) := by
  cases s
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> interval_cases v <;> rfl

theorem Grid.xlRows_row (b0 b1 b2 b3 : Bool) (g : Grid) {u : ℕ} (h : u < 16) :
    (Grid.xlRows b0 b1 b2 b3 g).row u = g.row (u ^^^ nib b0 b1 b2 b3) := by
  cases g
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> interval_cases u <;> rfl

theorem Grid.mapStrips_row (f : Strip → Strip) (g : Grid) {u : ℕ} (h : u < 16) :
    (Grid.mapStrips f g).row u = f (g.row u) := by
  cases g
  interval_cases u <;> rfl

theorem Strip.map_get (f : ℕ → ℕ) (s : Strip) {v : ℕ} (h : v < 16) :
    (Strip.map f s).get v = f (s.get v) := by
  cases s
  interval_cases v <;> rfl

theorem Strip.zip_get (f : ℕ → ℕ → ℕ) (s t : Strip) {v : ℕ} (h : v < 16) :
    (Strip.zip f s t).get v = f (s.get v) (t.get v) := by
  cases s
  cases t
  interval_cases v <;> rfl

theorem Grid.zip_row (f : ℕ → ℕ → ℕ) (g h : Grid) {u : ℕ} (hu : u < 16) :
    (Grid.zip f g h).row u = Strip.zip f (g.row u) (h.row u) := by
  cases g
  cases h
  interval_cases u <;> rfl

theorem nib_low (k : ℕ) :
    nib (k.testBit 0) (k.testBit 1) (k.testBit 2) (k.testBit 3) = k % 16 := by
  have h : ∀ i < 4, k.testBit i = (k % 16).testBit i := by
    intro i hi
    rw [show (16:ℕ) = 2 ^ 4 by rfl, Nat.testBit_mod_two_pow]
    simp [hi]
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]
  have : k % 16 < 16 := Nat.mod_lt _ (by omega)
  generalize k % 16 = m at *
  interval_cases m <;> rfl

theorem nib_high (k : ℕ) :
    nib (k.testBit 4) (k.testBit 5) (k.testBit 6) (k.testBit 7) = k / 16 % 16 := by
  have h : ∀ i, k.testBit (4 + i) = (k / 16).testBit i := by
    intro i
    rw [show (16:ℕ) = 2 ^ 4 by rfl, Nat.testBit_div_two_pow]
    rw [Nat.add_comm]
  rw [h 0, h 1, h 2, h 3, nib_low]

theorem div16_xor (z k : ℕ) : (z ^^^ k) / 16 = z / 16 ^^^ k / 16 := by
  have := Nat.shiftRight_xor_distrib (a := z) (b := k) (i := 4)
  simpa [Nat.shiftRight_eq_div_pow] using this

theorem mod16_xor (z k : ℕ) : (z ^^^ k) % 16 = z % 16 ^^^ k % 16 := by
  have := Nat.xor_mod_two_pow (a := z) (b := k) (n := 4)
  simpa using this

theorem Grid.xl_get (k : ℕ) (g : Grid) {z : ℕ} (hz : z < 256) (hk : k < 256) :
    (Grid.xl k g).get z = g.get (z ^^^ k) := by
  unfold Grid.xl Grid.get
  have hu : z / 16 < 16 := by omega
  rw [Grid.mapStrips_row _ _ hu, Grid.xlRows_row _ _ _ _ _ hu, nib_high,
    Strip.xl_get _ _ _ _ _ (Nat.mod_lt _ (by omega)), nib_low, div16_xor, mod16_xor,
    Nat.mod_eq_of_lt (show k / 16 < 16 by omega)]

theorem Grid.get_row {g : Grid} {u v : ℕ} (hv : v < 16) : g.get (16 * u + v) = (g.row u).get v := by
  unfold Grid.get
  rw [show (16 * u + v) / 16 = u by omega, show (16 * u + v) % 16 = v by omega]

theorem Grid.map_get (f : ℕ → ℕ) (g : Grid) {z : ℕ} (hz : z < 256) :
    (Grid.map f g).get z = f (g.get z) := by
  unfold Grid.map Grid.get
  rw [Grid.mapStrips_row _ _ (by omega), Strip.map_get _ _ (Nat.mod_lt _ (by omega))]

theorem Grid.zip_get (f : ℕ → ℕ → ℕ) (g h : Grid) {z : ℕ} (hz : z < 256) :
    (Grid.zip f g h).get z = f (g.get z) (h.get z) := by
  unfold Grid.get
  rw [Grid.zip_row _ _ _ (by omega), Strip.zip_get _ _ _ (Nat.mod_lt _ (by omega))]

theorem Grid.mate_row (g : Grid) {u : ℕ} (hu : u < 16) :
    (Grid.mate g).row u = Strip.zip Nat.lor (g.row u)
      (Strip.xl (u.testBit 0) (u.testBit 1) (u.testBit 2) (u.testBit 3) (g.row u)) := by
  cases g
  interval_cases u <;> rfl

theorem mate_index : ∀ z < 256, z ^^^ (z >>> 4) = 16 * (z / 16) + (z % 16 ^^^ z / 16) := by
  decide +kernel

theorem Grid.mate_get (g : Grid) {z : ℕ} (hz : z < 256) :
    (Grid.mate g).get z = g.get z ||| g.get (z ^^^ (z >>> 4)) := by
  have hu : z / 16 < 16 := by omega
  have hv : z % 16 < 16 := Nat.mod_lt _ (by omega)
  rw [mate_index z hz, Grid.get_row (xor_lt16 hv hu)]
  unfold Grid.get
  rw [Grid.mate_row _ hu, Strip.zip_get _ _ _ hv, Strip.xl_get _ _ _ _ _ hv, nib_low,
    Nat.mod_eq_of_lt hu]
  rfl

theorem Strip.meet_eq (acc : ℕ) (s : Strip) :
    Strip.meet acc s = s.toList.foldr Nat.land acc := by
  cases s
  rfl

theorem Grid.meet_eq (acc : ℕ) (g : Grid) :
    Grid.meet acc g = g.toList.foldr (fun s a => Strip.meet a s) acc := by
  cases g
  rfl

theorem foldr_land_testBit (xs : List ℕ) (acc b : ℕ) :
    (xs.foldr Nat.land acc).testBit b = true ↔ acc.testBit b = true ∧ ∀ x ∈ xs, x.testBit b = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    change (x &&& _).testBit b = true ↔ _
    rw [Nat.testBit_and, Bool.and_eq_true, ih]
    tauto

theorem getD_lt {α : Type} {l : List α} {i : ℕ} (h : i < l.length) (d : α) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem Strip.length_toList (s : Strip) : s.toList.length = 16 := rfl

theorem Grid.length_toList (g : Grid) : g.toList.length = 16 := rfl

theorem Strip.forall_get (s : Strip) (P : ℕ → Prop) :
    (∀ x ∈ s.toList, P x) ↔ ∀ v < 16, P (s.get v) := by
  constructor
  · intro h v hv
    apply h
    unfold Strip.get
    rw [getD_lt (by rw [Strip.length_toList]; exact hv)]
    exact List.getElem_mem _
  · intro h x hx
    obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hx
    have := h v (by rwa [Strip.length_toList] at hv)
    unfold Strip.get at this
    rwa [getD_lt] at this

theorem Grid.forall_row (g : Grid) (P : Strip → Prop) :
    (∀ s ∈ g.toList, P s) ↔ ∀ u < 16, P (g.row u) := by
  constructor
  · intro h u hu
    apply h
    unfold Grid.row
    rw [getD_lt (by rw [Grid.length_toList]; exact hu)]
    exact List.getElem_mem _
  · intro h x hx
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hx
    have := h u (by rwa [Grid.length_toList] at hu)
    unfold Grid.row at this
    rwa [getD_lt] at this

theorem Strip.meet_testBit (acc : ℕ) (s : Strip) (b : ℕ) :
    (Strip.meet acc s).testBit b = true ↔
      acc.testBit b = true ∧ ∀ v < 16, (s.get v).testBit b = true := by
  rw [Strip.meet_eq, foldr_land_testBit, Strip.forall_get _ (fun x => x.testBit b = true)]

theorem Grid.meet_testBit (acc : ℕ) (g : Grid) (b : ℕ) :
    (Grid.meet acc g).testBit b = true ↔
      acc.testBit b = true ∧ ∀ z < 256, (g.get z).testBit b = true := by
  rw [Grid.meet_eq]
  have key : ∀ xs : List Strip, (xs.foldr (fun s a => Strip.meet a s) acc).testBit b = true ↔
      acc.testBit b = true ∧ ∀ s ∈ xs, ∀ v < 16, (s.get v).testBit b = true := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
      rw [Strip.meet_testBit, ih]
      tauto
  rw [key, Grid.forall_row g (fun s => ∀ v < 16, (s.get v).testBit b = true)]
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun z hz => ?_⟩
    unfold Grid.get
    exact h _ (by omega) _ (Nat.mod_lt _ (by omega))
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun u hu v hv => ?_⟩
    have := h (16 * u + v) (by omega)
    rwa [Grid.get_row hv] at this

theorem lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

theorem sweep_cons (h : Grid) (k : ℕ) (ks : List ℕ) (acc : Grid) :
    sweep h (k :: ks) acc = sweep h ks (Grid.zip Nat.lor acc (Grid.xl k h)) := rfl

theorem sweep_testBit (h : Grid) (ks : List ℕ) (hks : ∀ k ∈ ks, k < 256) (acc : Grid)
    {z : ℕ} (hz : z < 256) (b : ℕ) :
    ((sweep h ks acc).get z).testBit b = true ↔
      (acc.get z).testBit b = true ∨ ∃ k ∈ ks, (h.get (z ^^^ k)).testBit b = true := by
  induction ks generalizing acc with
  | nil => simp [sweep]
  | cons k ks ih =>
    rw [sweep_cons, ih (fun x hx => hks x (List.mem_cons_of_mem _ hx)), Grid.zip_get _ _ _ hz,
      Grid.xl_get _ _ hz (hks k (List.mem_cons_self ..)), lor_eq, Nat.testBit_or, Bool.or_eq_true]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

theorem val_cons (p : ℕ) (ps : List ℕ) (b : ℕ) :
    val (p :: ps) b = (p.testBit b).toNat + 2 * val ps b := rfl

theorem val_addCarry (xs : List ℕ) (c b : ℕ) :
    val (addCarry xs c) b = val xs b + (c.testBit b).toNat := by
  induction xs generalizing c with
  | nil => simp [addCarry, val]
  | cons x xs ih =>
    change val (Nat.xor x c :: addCarry xs (Nat.land x c)) b = _
    rw [val_cons, ih, val_cons]
    change ((x ^^^ c).testBit b).toNat + 2 * (val xs b + ((x &&& c).testBit b).toNat) = _
    rw [Nat.testBit_xor, Nat.testBit_and]
    cases x.testBit b <;> cases c.testBit b <;> simp <;> omega

theorem val_addPlanes (xs ys : List ℕ) (c b : ℕ) :
    val (addPlanes xs ys c) b = val xs b + val ys b + (c.testBit b).toNat := by
  induction xs generalizing ys c with
  | nil =>
    change val (addCarry ys c) b = _
    rw [val_addCarry]
    simp [val]
  | cons x xs ih =>
    cases ys with
    | nil =>
      change val (addCarry (x :: xs) c) b = _
      rw [val_addCarry]
      simp [val]
    | cons y ys =>
      change val (Nat.xor (Nat.xor x y) c :: addPlanes xs ys
        (Nat.lor (Nat.land x y) (Nat.land c (Nat.xor x y)))) b = _
      rw [val_cons, ih, val_cons, val_cons]
      change ((x ^^^ y ^^^ c).testBit b).toNat +
        2 * (val xs b + val ys b + (((x &&& y) ||| (c &&& (x ^^^ y))).testBit b).toNat) = _
      simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
      cases x.testBit b <;> cases y.testBit b <;> cases c.testBit b <;> simp <;> omega

theorem val_single (x b : ℕ) : val [x] b = (x.testBit b).toNat := by simp [val]

theorem Strip.count_eq (s : Strip) : Strip.count s = (addPlanes (addPlanes (addPlanes (addPlanes [s.c0] [s.c1] 0) (addPlanes [s.c2] [s.c3] 0) 0) (addPlanes (addPlanes [s.c4] [s.c5] 0) (addPlanes [s.c6] [s.c7] 0) 0) 0) (addPlanes (addPlanes (addPlanes [s.c8] [s.c9] 0) (addPlanes [s.c10] [s.c11] 0) 0) (addPlanes (addPlanes [s.c12] [s.c13] 0) (addPlanes [s.c14] [s.c15] 0) 0) 0) 0) := by
  cases s
  rfl

theorem sum_getD (f : ℕ → ℕ) (l : List ℕ) :
    ∑ i ∈ range l.length, f (l.getD i 0) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
    omega

theorem Strip.val_count (s : Strip) (b : ℕ) :
    val (Strip.count s) b = ∑ v ∈ range 16, ((s.get v).testBit b).toNat := by
  have h := sum_getD (fun x => (x.testBit b).toNat) s.toList
  rw [Strip.length_toList] at h
  unfold Strip.get
  rw [h, Strip.count_eq]
  simp only [val_addPlanes, val_single, Nat.zero_testBit, Bool.toNat_false, add_zero,
    Strip.toList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem Grid.count_eq (g : Grid) : Grid.count g = (addPlanes (addPlanes (addPlanes (addPlanes (Strip.count (g.row 0)) (Strip.count (g.row 1)) 0) (addPlanes (Strip.count (g.row 2)) (Strip.count (g.row 3)) 0) 0) (addPlanes (addPlanes (Strip.count (g.row 4)) (Strip.count (g.row 5)) 0) (addPlanes (Strip.count (g.row 6)) (Strip.count (g.row 7)) 0) 0) 0) (addPlanes (addPlanes (addPlanes (Strip.count (g.row 8)) (Strip.count (g.row 9)) 0) (addPlanes (Strip.count (g.row 10)) (Strip.count (g.row 11)) 0) 0) (addPlanes (addPlanes (Strip.count (g.row 12)) (Strip.count (g.row 13)) 0) (addPlanes (Strip.count (g.row 14)) (Strip.count (g.row 15)) 0) 0) 0) 0) := by
  cases g
  rfl

theorem sum_range_sixteen (f : ℕ → ℕ) (n : ℕ) :
    ∑ z ∈ range (16 * n), f z = ∑ u ∈ range n, ∑ v ∈ range 16, f (16 * u + v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 16 * (n + 1) = 16 * n + 16 by omega, Finset.sum_range_add, ih,
      Finset.sum_range_succ (fun u => ∑ v ∈ range 16, f (16 * u + v)) n]

theorem Grid.val_count (g : Grid) (b : ℕ) :
    val (Grid.count g) b = ∑ z ∈ range 256, ((g.get z).testBit b).toNat := by
  have rows : val (Grid.count g) b = ∑ u ∈ range 16, val (Strip.count (g.row u)) b := by
    rw [Grid.count_eq]
    simp only [val_addPlanes, Nat.zero_testBit, Bool.toNat_false, add_zero,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    omega
  rw [rows, show (256:ℕ) = 16 * 16 by rfl, sum_range_sixteen]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Strip.val_count]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Grid.get_row (Finset.mem_range.mp hv)]

theorem equals_testBit {all : ℕ} {ps : List ℕ} {n b : ℕ}
    (h : (equals all ps n).testBit b = true) : all.testBit b = true ∧ val ps b = n := by
  induction ps generalizing n with
  | nil =>
    change (cond (Nat.beq n 0) all 0).testBit b = true at h
    cases hn : Nat.beq n 0
    · rw [hn] at h
      simp at h
    · rw [hn] at h
      exact ⟨h, by simp [val]; exact (Nat.beq_eq_true_eq _ _ ▸ hn).symm⟩
  | cons p ps ih =>
    change (Nat.land (cond (Nat.testBit n 0) p (Nat.xor all (Nat.land all p)))
      (equals all ps (Nat.shiftRight n 1))).testBit b = true at h
    rw [land_eq, Nat.testBit_and, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨ha, hv⟩ := ih h2
    refine ⟨ha, ?_⟩
    have e2 : n.shiftRight 1 = n / 2 := by
      have := Nat.shiftRight_eq_div_pow n 1
      simpa using this
    rw [val_cons, hv, e2]
    have hmod : (n.testBit 0).toNat = n % 2 := by
      rw [Nat.testBit_zero]
      by_cases hm : n % 2 = 1
      · simp [hm]
      · have : n % 2 = 0 := by omega
        simp [this]
    have hp : (p.testBit b).toNat = (n.testBit 0).toNat := by
      cases hn : n.testBit 0
      · rw [hn, Bool.cond_false, xor_eq, land_eq, Nat.testBit_xor, Nat.testBit_and, ha] at h1
        cases hpb : p.testBit b
        · rfl
        · rw [hpb] at h1
          simp at h1
      · rw [hn, Bool.cond_true] at h1
        rw [h1]
    rw [hp, hmod]
    omega

end MarkedTreeCut.FivePalette.Register.Tail
