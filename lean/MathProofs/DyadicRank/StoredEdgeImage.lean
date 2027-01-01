import MathProofs.DyadicRank.StoredEdgeCursors

/-! Relate a physical pair tape to the original directed lists
and permutation. Grouping, reversing and the fold occur only in
the specification. There is no extra pass to collect row heads. -/
noncomputable section
namespace DyadicRank.StoredEdge
open Batch (bits lt_two_pow)
open StoredLinked (firstCell width widths footprint Image Heads source)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window load)
open StoredPath (Chain)
variable {A n e c : ℕ} {m : Bank} {o : Order (Fin n)} {N : Route.Input n}

def values (xs : List (Item n)) (i : ℕ) :=
  xs.filterMap fun a => if i = a.1.val then some a.2 else none

theorem stable (xs : List (Item n)) (f : Lists n) (i : ℕ) :
    xs.reverse.foldl prepend f i = values xs i ++ f i := by
  induction xs with
  | nil => simp [values]
  | cons a xs ih =>
    rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,prepend,ih]
    by_cases h : i = a.1.val <;> simp [values,h]

structure Input (o : Order (Fin n)) (N : Route.Input n) (m : Bank) : Prop where
  room : footprint (width n (Arena.entries N)) n (Arena.entries N) ≤ m.size
  pairs : ∃ xs : List (Item n), xs.length = Arena.entries N+n ∧
    Tape (width n (Arena.entries N)) (bits n) m xs.reverse ∧
    (∀ x : Fin n, values xs x.val = N x) ∧ values xs n = o.vertices

theorem heads (xs : List (Fin n))
    (h : ∀ (i : ℕ) (hi : i < xs.length),
      Chain A (source m) (N xs[i]) (load A (c+i*A) m).val) : Heads A m N c xs := by
  induction xs generalizing c with
  | nil => trivial
  | cons x xs ih =>
    have hu := h 0 (by simp)
    simp only [List.getElem_cons_zero,Nat.zero_mul,Nat.add_zero] at hu
    refine ⟨hu,ih ?_⟩
    intro i hi
    have ht := h (i+1) (by simpa using hi)
    rw [List.getElem_cons_succ,Nat.succ_mul,← Nat.add_assoc,Nat.add_right_comm c] at ht
    exact ht

theorem image (xs : List (Item n)) (hg : ∀ x : Fin n, values xs x.val = N x)
    (ho : values xs n = o.vertices) (hr : (n+1)*A ≤ m.size) (ha : (n+1)*A < 2^A)
    (h : Slots A (firstCell A n) m (xs.reverse.foldl prepend (fun _ => []))) :
    Image A o N m := by
  have hc (i : ℕ) (hi : i ≤ n) :
      Chain A (source m) (values xs i) (load A (i*A) m).val := by
    have t := (h i hi).chain (Window.refl _ _ m)
    rwa [stable,List.append_nil] at t
  refine ⟨hr,ha,heads _ ?_,ho ▸ hc n le_rfl⟩
  intro i hi
  have hi' : i < n := by simpa using hi
  rw [← hg,List.getElem_finRange,Nat.zero_add]
  exact hc i hi'.le

def unpack (n e : ℕ) (m : Bank) :=
  let A := width n e
  let z := setup A n e (bits n)
  let d := clear A z.1 0 ⟨m,0⟩
  let t := scan A (bits n) z.2.1 z.2.2.1 z.2.2.2.1 d
  (t.mem,t.cost+z.2.2.2.2)

def price (n e : ℕ) :=
  let A := width n e
  startFee A n + (e+n)*stepFee A (bits n) + 1 + setupFee A

set_option maxHeartbeats 1200000 in
theorem unpack_spec (h : Input o N m) :
    let e := Arena.entries N
    let A := width n e
    let z := unpack n e m
    Window 0 (footprint A n e) m z.1 ∧ Image A o N z.1 ∧ z.2 = price n e := by
  intro e A
  obtain ⟨xs,hl,ht,hg,ho⟩ := h.pairs
  have hlen : xs.reverse.length = e+n := by rw [List.length_reverse]; exact hl
  have hb : (n+1)*A ≤ atCell A n (e+n) :=
    (Nat.le_add_left _ 1).trans (Nat.le_add_right _ _)
  have ha : atCell A n (e+n) < 2^A := (widths n e).2
  have hw : bits n ≤ A := (limits n e).2.2.2
  have hr := hb.trans h.room
  have hf := hb.trans_lt ha
  obtain ⟨hu,hz,hc⟩ := start_spec hr hf (atCell A n (e+n))
  have hkeep := ht.keep hu (Or.inl (Nat.le_add_left _ _))
  have hm : atCell A n (e+n) ≤ (clear A (n+1) 0 ⟨m,0⟩).mem.size :=
    h.room.trans_eq hu.size.symm
  rw [← hlen] at hz hm ha
  obtain ⟨hs,he,hp⟩ := scan_spec (lt_two_pow n) hw hkeep hz hm ha
    (clear A (n+1) 0 ⟨m,0⟩).cost
  rw [hlen] at hs he hp
  have hx := (hu.widen le_rfl hb).trans he
  have hy := image xs hg ho (hr.trans_eq hx.size.symm) hf hs
  conv at hp => rhs; rw [hc]
  dsimp only [unpack]
  rw [setup_eq]
  exact ⟨hx,hy,congrArg (· + setupFee A) hp⟩

end DyadicRank.StoredEdge
