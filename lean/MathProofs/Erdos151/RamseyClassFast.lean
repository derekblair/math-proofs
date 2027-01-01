import MathProofs.Erdos151.RamseyClassMatch
import MathProofs.Erdos151.RamseyPacked
import MathProofs.Erdos151.RamseyPacked

/-! The coefficients of the kinds at pairs of positions, by the values of the
positions and by bit masks of the lists of positions.

The kernel unfolds a numeral of `Fin n` and a membership of `Fin n` in a list
before it can compare them, and it unfolds a list again at every unknown of a
leaf. `Kind.coeffN` is `Kind.coeff` at the values of the positions
(`Kind.coeffN_eq`), and `Kind.coeffM` is the same with the lists of positions
of a kind given by bit masks (`Kind.coeffM_masks`). A leaf whose chunks pass
with the masks of its entries passes (`Leaf.check_ofM`). The bounds and the
other conditions are unchanged. -/
open Finset

namespace Erdos151

/-- The values of a pair of positions determine the pair. -/
theorem Fin.pair_val_eq_iff {n : ℕ} (p : Fin n × Fin n) (x y : Fin n) :
    (p.1.val, p.2.val) = ((x : ℕ), (y : ℕ)) ↔ p = (x, y) := by
  simp [Prod.ext_iff, Fin.val_eq_val]

/-- A position of a list, by its value. -/
def Kind.hasN (T : List (Fin n)) (a : ℕ) : Bool := decide (a ∈ T.map Fin.val)

theorem Kind.hasN_eq (T : List (Fin n)) (x : Fin n) : Kind.hasN T x.val = T.contains x := by
  induction T with
  | nil => rfl
  | cons y T ih =>
      simp only [Kind.hasN, List.map_cons, List.mem_cons, List.contains_cons] at ih ⊢
      by_cases h : x = y
      · subst h
        simp
      · have hv : x.val ≠ y.val := fun e => h ((Fin.val_inj).mp e)
        have hb : (x == y) = false := by simp [h]
        have hd : decide (x.val = y.val ∨ x.val ∈ List.map Fin.val T) =
            decide (x.val ∈ List.map Fin.val T) := by simp [hv]
        rw [hb, Bool.false_or, hd, ih]

/-- The indicator of the two orders of a pair of positions, by the values. -/
def pairCoeffN (i j : Fin n) (a b : ℕ) : ℤ :=
  if (a, b) = ((i : ℕ), (j : ℕ)) ∨ (a, b) = ((j : ℕ), (i : ℕ)) then 1 else 0

theorem pairCoeffN_eq (i j : Fin n) (p : Fin n × Fin n) :
    pairCoeffN i j p.1.val p.2.val = if p = (i, j) ∨ p = (j, i) then 1 else 0 := by
  simp only [pairCoeffN, Fin.pair_val_eq_iff]

theorem pairCoeff_eq_pairCoeffN (i j : Fin n) (p : Fin n × Fin n) :
    pairCoeff i j p = pairCoeffN i j p.1.val p.2.val := by
  rw [pairCoeffN_eq]
  unfold pairCoeff
  split
  · next h => subst h; simp
  · rfl

/-- The coefficient of a kind at a pair of positions, by the values of the positions. -/
def Kind.coeffN : Kind n → ℕ → ℕ → ℤ
  | .total, _, _ => 1
  | .cap i, a, b => -((if a = (i : ℕ) then 1 else 0) + (if b = (i : ℕ) then 1 else 0))
  | .paircap i j, a, b => -pairCoeffN i j a b
  | .floor _K T, a, b => if Kind.hasN T a && Kind.hasN T b then 1 else 0
  | .innerFloor _K T, a, b => if Kind.hasN T a && Kind.hasN T b then 1 else 0
  | .impossibleInnerFloor _ _, _, _ => 0
  | .contact x y, a, b => pairCoeffN x y a b
  | .pair i j _, a, b => pairCoeffN i j a b
  | .nosilent x y _ _, a, b => pairCoeffN x y a b
  | .sees i _ R, a, b =>
      (if a = (i : ℕ) && Kind.hasN R b then 1 else 0) + (if b = (i : ℕ) && Kind.hasN R a then 1 else 0)
  | .hit x y, a, b => pairCoeffN x y a b
  | .silent _ _ T, a, b => if Kind.hasN T a && Kind.hasN T b then 1 else 0
  | .impossibleFloor _ _, _, _ => 0
  | .impossibleSilent _ _ _, _, _ => 0
  | .le i j _, a, b => -pairCoeffN i j a b
  | .ge i j _, a, b => pairCoeffN i j a b

/-- The coefficients by value are the coefficients. -/
theorem Kind.coeffN_eq (k : Kind n) (p : Fin n × Fin n) : k.coeffN p.1.val p.2.val = k.coeff p := by
  cases k with
  | total => rfl
  | cap i => simp only [Kind.coeffN, Kind.coeff, Fin.val_eq_val]
  | paircap i j => rw [Kind.coeffN, Kind.coeff, pairCoeff_eq_pairCoeffN]
  | floor K T =>
      simp only [Kind.coeffN, Kind.coeff, Bool.and_eq_true]
      simp only [Kind.hasN_eq]
  | innerFloor K T =>
      simp only [Kind.coeffN, Kind.coeff, Bool.and_eq_true]
      simp only [Kind.hasN_eq]
  | impossibleInnerFloor K T => rfl
  | contact x y => rw [Kind.coeffN, Kind.coeff, pairCoeffN_eq]
  | pair i j d => rw [Kind.coeffN, Kind.coeff, pairCoeff_eq_pairCoeffN]
  | nosilent x y i j => rw [Kind.coeffN, Kind.coeff, pairCoeffN_eq]
  | sees i a R =>
      simp only [Kind.coeffN, Kind.coeff, Bool.and_eq_true, Fin.val_eq_val, decide_eq_true_eq]
      simp only [Kind.hasN_eq]
  | hit x y => rw [Kind.coeffN, Kind.coeff, pairCoeffN_eq]
  | silent x y T =>
      simp only [Kind.coeffN, Kind.coeff, Bool.and_eq_true]
      simp only [Kind.hasN_eq]
  | impossibleFloor K T => rfl
  | impossibleSilent x y T => rfl
  | le i j k => rw [Kind.coeffN, Kind.coeff, pairCoeff_eq_pairCoeffN]
  | ge i j k => rw [Kind.coeffN, Kind.coeff, pairCoeff_eq_pairCoeffN]

/-- The coefficient of a row by value, and by value and mask. -/
def Row.coeffN (r : Row n) (a b : ℕ) : ℤ :=
  match r with
  | .pos k => k.coeffN a b
  | .neg k => -k.coeffN a b

/-- The row of a row, with the coefficients by value; the bound is not used. -/
def Row.rowN (cfg : Config) (r : Row cfg.n) : FRow (ℕ × ℕ) := ⟨fun q => r.coeffN q.1 q.2, 0⟩

/-- The rows of one leaf with their multipliers, with the coefficients by value. -/
def Leaf.rowsN (cfg : Config) (entries : List (Row cfg.n × ℤ)) :
    List (FRow (ℕ × ℕ) × ℤ) :=
  entries.map fun e => (e.1.rowN cfg, e.2)

/-! ### Bit masks of the lists of positions -/

/-- Membership in a list of natural numbers is a decision. -/
theorem List.contains_eq_decide (l : List ℕ) (a : ℕ) : l.contains a = decide (a ∈ l) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp

/-- The keys of a list of positions with digit one are the positions. -/
theorem Cnt.keys_map_one (l : List ℕ) : Cnt.keys (l.map fun x => (x, 1)) = l := by
  simp [Cnt.keys, Function.comp_def]

/-- The digits of a list of positions with digit one are below two. -/
theorem Cnt.digitsBelow_map_one (l : List ℕ) : Cnt.digitsBelow 2 (l.map fun x => (x, 1)) := by
  intro p hp
  simp only [List.mem_map] at hp
  obtain ⟨x, _, hx⟩ := hp
  simp [← hx]

/-- The bit mask of a list of positions. -/
def Cnt.bitmask (l : List ℕ) : ℕ := Cnt.packL 2 (l.map fun x => (x, 1))

/-- The positions of a number, by a bit mask: a shift and a mask in the kernel. -/
def Kind.hasM (m a : ℕ) : Bool := Nat.testBit m a

/-- The bit mask of a list of distinct positions holds exactly the positions of the list. -/
theorem Kind.hasM_bitmask (l : List ℕ) (h : l.Nodup) (a : ℕ) : Kind.hasM (Cnt.bitmask l) a = l.contains a := by
  unfold Kind.hasM Cnt.bitmask
  rw [Cnt.dig2_eq_testBit]
  by_cases hm : a ∈ l
  · have hmem : Cnt.dig 2 (Cnt.packL 2 (l.map fun x => (x, 1))) a = 1 :=
      Cnt.dig_packL_mem 2 (by decide) _ (by rw [Cnt.keys_map_one]; exact h) (Cnt.digitsBelow_map_one _)
        (a, 1) (by simpa using hm)
    rw [hmem]
    simp [hm]
  · have hnot : Cnt.dig 2 (Cnt.packL 2 (l.map fun x => (x, 1))) a = 0 :=
      Cnt.dig_packL_not 2 (by decide) _ (by rw [Cnt.keys_map_one]; exact h) (Cnt.digitsBelow_map_one _) a
        (by rw [Cnt.keys_map_one]; exact hm)
    rw [hnot]
    simp [hm]

/-- The lists of positions of a kind, by value. -/
def Kind.listsN : Kind n → List (List ℕ)
  | .floor _K T => [T.map Fin.val]
  | .innerFloor _K T => [T.map Fin.val]
  | .sees _ _ R => [R.map Fin.val]
  | .silent _ _ T => [T.map Fin.val]
  | _ => []

/-- The bit masks of the lists of positions of a kind. -/
def Kind.masksN (k : Kind n) : List ℕ := k.listsN.map Cnt.bitmask

/-- The coefficient of a kind at a pair of positions, by the values of the positions and
the bit masks of its lists. -/
def Kind.coeffM : Kind n → List ℕ → ℕ → ℕ → ℤ
  | .total, _, _, _ => 1
  | .cap i, _, a, b => -((if a = (i : ℕ) then 1 else 0) + (if b = (i : ℕ) then 1 else 0))
  | .paircap i j, _, a, b => -pairCoeffN i j a b
  | .floor _ _, ms, a, b => if Kind.hasM (ms.getD 0 0) a && Kind.hasM (ms.getD 0 0) b then 1 else 0
  | .innerFloor _ _, ms, a, b => if Kind.hasM (ms.getD 0 0) a && Kind.hasM (ms.getD 0 0) b then 1 else 0
  | .impossibleInnerFloor _ _, _, _, _ => 0
  | .contact x y, _, a, b => pairCoeffN x y a b
  | .pair i j _, _, a, b => pairCoeffN i j a b
  | .nosilent x y _ _, _, a, b => pairCoeffN x y a b
  | .sees i _ _, ms, a, b =>
      (if a = (i : ℕ) && Kind.hasM (ms.getD 0 0) b then 1 else 0) +
        (if b = (i : ℕ) && Kind.hasM (ms.getD 0 0) a then 1 else 0)
  | .hit x y, _, a, b => pairCoeffN x y a b
  | .silent _ _ _, ms, a, b => if Kind.hasM (ms.getD 0 0) a && Kind.hasM (ms.getD 0 0) b then 1 else 0
  | .impossibleFloor _ _, _, _, _ => 0
  | .impossibleSilent _ _ _, _, _, _ => 0
  | .le i j _, _, a, b => -pairCoeffN i j a b
  | .ge i j _, _, a, b => pairCoeffN i j a b

/-- With its own masks, a kind whose first list is `T` tests the positions of `T`. -/
theorem Kind.hasM_masksN_head {k : Kind n} (hnd : ∀ l ∈ k.listsN, l.Nodup) {T : List (Fin n)}
    (hT : k.listsN = [T.map Fin.val]) (x : ℕ) : Kind.hasM ((k.masksN).getD 0 0) x = Kind.hasN T x := by
  have h1 : k.masksN = [Cnt.bitmask (T.map Fin.val)] := by
    simp only [Kind.masksN, hT, List.map_cons, List.map_nil]
  rw [h1]
  have h2 : (T.map Fin.val).Nodup := hnd _ (by rw [hT]; exact List.mem_cons_self ..)
  rw [List.getD_cons_zero, Kind.hasM_bitmask _ h2 x, Kind.hasN, List.contains_eq_decide]

/-- With its own masks, and distinct positions in its lists, a kind has the same
coefficients as by value. -/
theorem Kind.coeffM_masks (k : Kind n) (hnd : ∀ l ∈ k.listsN, l.Nodup) (a b : ℕ) :
    k.coeffM (k.masksN) a b = k.coeffN a b := by
  cases k with
  | floor K T =>
      show (if Kind.hasM (((Kind.floor K T).masksN).getD 0 0) a &&
          Kind.hasM (((Kind.floor K T).masksN).getD 0 0) b then 1 else 0) =
        (if Kind.hasN T a && Kind.hasN T b then 1 else 0)
      rw [Kind.hasM_masksN_head hnd rfl a, Kind.hasM_masksN_head hnd rfl b]
  | innerFloor K T =>
      show (if Kind.hasM (((Kind.innerFloor K T).masksN).getD 0 0) a &&
          Kind.hasM (((Kind.innerFloor K T).masksN).getD 0 0) b then 1 else 0) =
        (if Kind.hasN T a && Kind.hasN T b then 1 else 0)
      rw [Kind.hasM_masksN_head hnd rfl a, Kind.hasM_masksN_head hnd rfl b]
  | silent x y T =>
      show (if Kind.hasM (((Kind.silent x y T).masksN).getD 0 0) a &&
          Kind.hasM (((Kind.silent x y T).masksN).getD 0 0) b then 1 else 0) =
        (if Kind.hasN T a && Kind.hasN T b then 1 else 0)
      rw [Kind.hasM_masksN_head hnd rfl a, Kind.hasM_masksN_head hnd rfl b]
  | sees i x R =>
      show (if a = (i : ℕ) && Kind.hasM (((Kind.sees i x R).masksN).getD 0 0) b then 1 else 0) +
          (if b = (i : ℕ) && Kind.hasM (((Kind.sees i x R).masksN).getD 0 0) a then 1 else 0) =
        (if a = (i : ℕ) && Kind.hasN R b then 1 else 0) +
          (if b = (i : ℕ) && Kind.hasN R a then 1 else 0)
      rw [Kind.hasM_masksN_head hnd rfl b, Kind.hasM_masksN_head hnd rfl a]
  | _ => rfl

/-- The lists of positions of a well-formed kind have distinct positions. -/
theorem Kind.listsN_nodup_of_ok {cfg : Config} {k : Kind cfg.n} (h : k.ok cfg = true) :
    ∀ l ∈ k.listsN, l.Nodup := by
  cases k with
  | floor K T =>
      intro l hl
      simp only [Kind.listsN, List.mem_cons, List.not_mem_nil, or_false] at hl
      obtain ⟨hT, _⟩ := of_decide_eq_true h
      subst hl
      rw [hT]
      exact (Config.insideList_nodup cfg K).map Fin.val_injective
  | innerFloor K T =>
      intro l hl
      simp only [Kind.listsN, List.mem_cons, List.not_mem_nil, or_false] at hl
      obtain ⟨hT, _⟩ := of_decide_eq_true h
      subst hl
      rw [hT]
      exact (Config.insideList_nodup cfg K).map Fin.val_injective
  | sees i x R =>
      intro l hl
      simp only [Kind.listsN, List.mem_cons, List.not_mem_nil, or_false] at hl
      obtain ⟨_, hR⟩ := of_decide_eq_true h
      subst hl
      rw [hR]
      exact (Config.rowList_nodup cfg x).map Fin.val_injective
  | silent x y T =>
      intro l hl
      simp only [Kind.listsN, List.mem_cons, List.not_mem_nil, or_false] at hl
      obtain ⟨_, _, hT, _⟩ := of_decide_eq_true h
      subst hl
      rw [hT]
      exact (Config.insideList_nodup cfg (cfg.lab y)).map Fin.val_injective
  | _ => intro l hl; simp [Kind.listsN] at hl

/-! ### Leaves -/

theorem Row.coeffN_eq (cfg : Config) (r : Row cfg.n) (p : Fin cfg.n × Fin cfg.n) :
    r.coeffN p.1.val p.2.val = (r.row cfg).coeff p := by
  cases r with
  | pos k => exact Kind.coeffN_eq k p
  | neg k =>
      show -k.coeffN p.1.val p.2.val = -k.coeff p
      rw [Kind.coeffN_eq]

def Row.coeffM (r : Row n) (ms : List ℕ) (a b : ℕ) : ℤ :=
  match r with
  | .pos k => k.coeffM ms a b
  | .neg k => -k.coeffM ms a b

theorem Row.coeffM_masks (r : Row n) (hnd : ∀ l ∈ r.kind.listsN, l.Nodup) (a b : ℕ) :
    r.coeffM (r.kind.masksN) a b = r.coeffN a b := by
  cases r with
  | pos k => exact Kind.coeffM_masks k hnd a b
  | neg k =>
      show -k.coeffM (k.masksN) a b = -k.coeffN a b
      rw [Kind.coeffM_masks k hnd a b]

/-- The coefficient of a row by value is the coefficient of the row. -/
theorem Row.coeff_rowN (cfg : Config) (r : Row cfg.n) (p : Fin cfg.n × Fin cfg.n) :
    (r.rowN cfg).coeff (p.1.val, p.2.val) = (r.row cfg).coeff p := Row.coeffN_eq cfg r p

/-- The combined coefficient at a pair of positions, by value, is the combined
coefficient. -/
theorem Leaf.combinedAt_N (cfg : Config) (entries : List (Row cfg.n × ℤ)) (p : Fin cfg.n × Fin cfg.n) :
    Farkas.combinedAt (p.1.val, p.2.val) (Leaf.rowsN cfg entries) =
      Farkas.combinedAt p (Leaf.rows cfg entries) := by
  induction entries generalizing p with
  | nil => rfl
  | cons e t ih =>
      simp only [Leaf.rowsN, Leaf.rows, Farkas.combinedAt, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, Row.coeff_rowN]

/-- The multipliers give a nonpositive combined coefficient at every unknown of
one chunk, by the values of the positions. -/
def Leaf.unkPartN (cfg : Config) (entries : List (Row cfg.n × ℤ))
    (chunk : List (Fin cfg.n × Fin cfg.n)) : Bool :=
  chunk.all fun p => Farkas.combinedAt (p.1.val, p.2.val) (Leaf.rowsN cfg entries) ≤ 0

theorem Leaf.unkPart_of_N {cfg : Config} {entries : List (Row cfg.n × ℤ)}
    {chunk : List (Fin cfg.n × Fin cfg.n)} (h : Leaf.unkPartN cfg entries chunk = true) :
    Leaf.unkPart cfg entries chunk = true := by
  simp only [Leaf.unkPartN, Leaf.unkPart, List.all_eq_true] at h ⊢
  intro p hp
  have h1 := h p hp
  rw [Leaf.combinedAt_N] at h1
  exact h1

/-- Check one leaf. The entries are given by `ok`, the unknowns in chunks by
the coefficients by value, and the remaining conditions by `hr`. -/
theorem Leaf.check_ofN {cfg : Config} {entries ok : List (Row cfg.n × ℤ)}
    {chunks : List (List (Fin cfg.n × Fin cfg.n))} {path : List (Row cfg.n)}
    (hok : Leaf.okPart cfg path ok = true) (he : ok = entries)
    (hU : cfg.unknownList = chunks.flatMap id)
    (hc : ∀ c ∈ chunks, Leaf.unkPartN cfg entries c = true)
    (hr : Leaf.restPart cfg entries = true) : Leaf.check cfg path entries = true := by
  refine Leaf.check_of hok he hU ?_ hr
  intro c hc'
  exact Leaf.unkPart_of_N (hc c hc')

/-- The first component of a member of a zip is a member of the first list. -/
theorem List.fst_mem_zip {α β : Type*} : ∀ (e : α × β) (es : List α) (ms : List β),
    e ∈ es.zip ms → e.1 ∈ es
  | _, [], _ => fun h => absurd h (by simp)
  | _, _ :: _, [] => fun h => absurd h (by simp)
  | (a, m), b :: t, n :: ms' => fun h => by
      simp only [List.zip_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · rw [← Prod.mk.inj h |>.1]
        exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.fst_mem_zip _ _ _ h)

/-- Zipping a list with its image under a function. -/
theorem List.zip_map_same {α β : Type*} (l : List α) (f : α → β) :
    l.zip (l.map f) = l.map fun e => (e, f e) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.zip_cons_cons, List.map_cons, ih]

/-- The rows of one leaf with their multipliers and the bit masks of the lists
of positions of the entries. -/
def Leaf.rowsM (entries : List (Row n × ℤ)) (ms : List (List ℕ)) : List (FRow (ℕ × ℕ) × ℤ) :=
  (entries.zip ms).map fun e => (⟨fun q => e.1.1.coeffM e.2 q.1 q.2, 0⟩, e.1.2)

/-- The multipliers give a nonpositive combined coefficient at every unknown of
one chunk, by the values of the positions and the bit masks. -/
def Leaf.unkPartM (entries : List (Row n × ℤ)) (ms : List (List ℕ))
    (chunk : List (Fin n × Fin n)) : Bool :=
  chunk.all fun p => Farkas.combinedAt (p.1.val, p.2.val) (Leaf.rowsM entries ms) ≤ 0

/-- With masks that give the coefficients by value, the combined coefficients
are the combined coefficients by value. -/
theorem Leaf.combinedAt_M {n : ℕ} (entries : List (Row n × ℤ)) (ms : List (List ℕ)) (q : ℕ × ℕ)
    (hlen : entries.length ≤ ms.length)
    (h : ∀ e ∈ entries.zip ms, ∀ a b, e.1.1.coeffM e.2 a b = e.1.1.coeffN a b) :
    Farkas.combinedAt q (Leaf.rowsM entries ms) =
      Farkas.combinedAt q (entries.map fun e => (⟨fun q => e.1.coeffN q.1 q.2, 0⟩, e.2)) := by
  induction entries generalizing ms with
  | nil => rfl
  | cons e t ih =>
      match ms, hlen with
      | m :: ms', hlen =>
          simp only [Leaf.rowsM, List.zip_cons_cons, List.map_cons, Farkas.combinedAt, List.sum_cons]
          rw [h (e, m) (List.mem_cons_self ..) q.1 q.2]
          show e.2 * e.1.coeffN q.1 q.2 + _ = e.2 * e.1.coeffN q.1 q.2 + _
          exact congrArg _ (ih ms' (by simpa using hlen) fun e' he' => h e' (List.mem_cons_of_mem _ he'))

/-- A chunk that passes by value and mask passes by value. -/
theorem Leaf.unkPart_of_M {cfg : Config} {entries : List (Row cfg.n × ℤ)} {ms : List (List ℕ)}
    {chunk : List (Fin cfg.n × Fin cfg.n)} (hok : ∀ e ∈ entries, e.1.kind.ok cfg = true)
    (hlen : entries.length ≤ ms.length)
    (h : ∀ e ∈ entries.zip ms, e.2 = e.1.1.kind.masksN)
    (hc : Leaf.unkPartM entries ms chunk = true) : Leaf.unkPartN cfg entries chunk = true := by
  simp only [Leaf.unkPartM, Leaf.unkPartN, List.all_eq_true] at hc ⊢
  intro p hp
  have hper : ∀ e ∈ entries.zip ms, ∀ a b, e.1.1.coeffM e.2 a b = e.1.1.coeffN a b := by
    intro e he a b
    rw [h e he]
    exact Row.coeffM_masks e.1.1 (Kind.listsN_nodup_of_ok (hok e.1 (List.fst_mem_zip e entries ms he))) a b
  have h1 := hc p hp
  rw [Leaf.combinedAt_M entries ms _ hlen hper] at h1
  exact h1

/-- Check one leaf. The entries are given by `ok`, the unknowns in chunks by
the values of the positions and the bit masks of the entries, and the remaining
conditions by `hr`. -/
theorem Leaf.check_ofM {cfg : Config} {entries ok : List (Row cfg.n × ℤ)} {ms : List (List ℕ)}
    {chunks : List (List (Fin cfg.n × Fin cfg.n))} {path : List (Row cfg.n)}
    (hok : Leaf.okPart cfg path ok = true) (he : ok = entries)
    (hU : cfg.unknownList = chunks.flatMap id)
    (hms : ms = entries.map fun e => e.1.kind.masksN)
    (hc : ∀ c ∈ chunks, Leaf.unkPartM entries ms c = true)
    (hr : Leaf.restPart cfg entries = true) : Leaf.check cfg path entries = true := by
  refine Leaf.check_ofN hok he hU ?_ hr
  intro c hc'
  refine Leaf.unkPart_of_M ?_ ?_ ?_ (hc c hc')
  · rw [he] at hok
    rw [Leaf.okPart, List.all_eq_true] at hok
    intro e he
    have h3 := hok e he
    simp only [Bool.and_eq_true, Bool.and_assoc] at h3
    exact h3.2.1
  · rw [hms, List.length_map]
  · rw [hms, List.zip_map_same]
    intro e he
    simp only [List.mem_map] at he
    obtain ⟨a, _, ha⟩ := he
    rw [← ha]

end Erdos151
