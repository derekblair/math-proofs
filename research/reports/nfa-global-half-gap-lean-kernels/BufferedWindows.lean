import RamseyPairs

namespace BufferedWindows

variable {Alphabet M : Type*} [Monoid M] [Fintype M]

/-- The subword between two cut positions, with a half-open right end. -/
def slice (w : List Alphabet) (a b : ℕ) : List Alphabet :=
  (w.drop a).take (b-a)

theorem slice_length (w : List Alphabet) {a b : ℕ}
    (_hab : a ≤ b) (hb : b ≤ w.length) :
    (slice w a b).length = b-a := by
  rw [slice, List.length_take, List.length_drop, min_eq_left]
  omega

theorem slice_concat (w : List Alphabet) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    slice w a c = slice w a b ++ slice w b c := by
  unfold slice
  rw [show c-a = (b-a)+(c-b) by omega, List.take_add, List.drop_drop]
  rw [show a+(b-a)=b by omega]

theorem prefix_split (w : List Alphabet) {a b : ℕ} (hab : a ≤ b) :
    w.take b = w.take a ++ slice w a b := by
  calc
    w.take b = w.take (a+(b-a)) := congrArg (fun n => w.take n) (by omega)
    _ = w.take a ++ slice w a b := List.take_add

theorem suffix_split (w : List Alphabet) {a b : ℕ} (hab : a ≤ b) :
    w.drop a = slice w a b ++ w.drop b := by
  unfold slice
  rw [← show a+(b-a)=b by omega, ← List.drop_drop]
  simp

variable (tag : List Alphabet → M)
variable (tag_append : ∀ u v, tag (u++v)=tag u*tag v)

/-- A retained middle factor and its left/right support buffers. -/
structure Mark (w : List Alphabet) where
  left : ℕ
  start : ℕ
  stop : ℕ
  right : ℕ
  color : M
  left_lt : left < start
  nonempty : start < stop
  right_lt : stop < right
  end_le : right ≤ w.length
  leftTag : tag (slice w left start) = color
  middleTag : tag (slice w start stop) = color
  rightTag : tag (slice w stop right) = color
  idem : color*color=color

def blockSize (M : Type*) [Fintype M] : ℕ :=
  RamseyPairs.bound (Fintype.card M) 4

omit [Monoid M] in
theorem blockSize_positive : 0 < blockSize M :=
  Nat.pow_pos (Nat.succ_pos _)

include tag_append

theorem exists_mark (w : List Alphabet) (lo hi : ℕ) (hend : hi ≤ w.length)
    (hsize : blockSize M ≤ hi+1-lo) :
    ∃ t : Mark tag w, lo ≤ t.left ∧ t.right ≤ hi := by
  let c := fun a b => tag (slice w a b)
  obtain ⟨e,h,hem,hcol,hidem⟩ :=
    RamseyPairs.exists_four_idempotent_cuts c
      (fun a b d hab hbd => by dsimp [c]; rw [slice_concat w hab.le hbd.le, tag_append])
      (Finset.Icc lo hi) (by rwa [Nat.card_Icc])
  have h01 : (0 : Fin 4) < 1 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  refine ⟨⟨e 0,e 1,e 2,e 3,h,e.strictMono h01,e.strictMono h12,e.strictMono h23,
    (Finset.mem_Icc.mp (hem 3)).2.trans hend,
    hcol 0 1 h01,hcol 1 2 h12,hcol 2 3 h23,hidem⟩,
    (Finset.mem_Icc.mp (hem 0)).1,(Finset.mem_Icc.mp (hem 3)).2⟩

/-- The actual word yields one mark per entire fixed-width window. Adjacent
windows can share a cutoff, but their marked substrings have strict gaps. -/
theorem many_disjoint_marks (w : List Alphabet) :
    ∃ t : Fin (w.length / blockSize M) → Mark tag w,
      (∀ (i : Fin (w.length / blockSize M)), (i : ℕ)*blockSize M ≤ (t i).left ∧
        (t i).right ≤ ((i : ℕ)+1)*blockSize M) ∧
      ∀ (i j : Fin (w.length / blockSize M)), i < j → (t i).stop < (t j).start := by
  classical
  let B := blockSize M
  have hb : 0 < B := blockSize_positive
  have localMark (i : Fin (w.length / blockSize M)) :
      ∃ t : Mark tag w, (i : ℕ)*B ≤ t.left ∧ t.right ≤ ((i : ℕ)+1)*B := by
    have hc : (i : ℕ)+1 ≤ w.length / B := i.isLt
    have he := (Nat.le_div_iff_mul_le hb).mp hc
    have hs : blockSize M ≤ ((i : ℕ)+1)*B+1-(i : ℕ)*B := by
      unfold B at *
      simp only [Nat.add_mul, one_mul]
      omega
    exact exists_mark tag tag_append w _ _ he hs
  choose t ht using localMark
  refine ⟨t, ht, ?_⟩
  intro i j hij
  have hij' : (i : ℕ)+1 ≤ (j : ℕ) := by exact hij
  exact (t i).right_lt.trans_le ((ht i).2.trans
    ((Nat.mul_le_mul_right _ hij').trans ((ht j).1.trans (t j).left_lt.le)))

omit [Fintype M] in
theorem prefix_absorbs (w : List Alphabet) (t : Mark tag w) :
    tag (w.take t.start) * t.color = tag (w.take t.start) := by
  rw [prefix_split w t.left_lt.le, tag_append, t.leftTag, mul_assoc, t.idem]

omit [Fintype M] in
theorem suffix_absorbs (w : List Alphabet) (t : Mark tag w) :
    t.color * tag (w.drop t.stop) = tag (w.drop t.stop) := by
  rw [suffix_split w t.right_lt.le, tag_append, t.rightTag, ← mul_assoc, t.idem]



omit [Fintype M] in
theorem gap_stabilizes (w : List Alphabet) (x y : Mark tag w)
    (hs : x.right ≤ y.left) (hc : x.color = y.color)
    (hp : tag (w.take x.start) = tag (w.take y.start))
    (hz : tag (w.drop x.stop) = tag (w.drop y.stop)) :
    let L := tag (w.take x.start)
    let R := tag (w.drop x.stop)
    let V := tag (slice w x.stop y.start)
    x.color*V=V ∧ V*x.color=V ∧ L*V=L ∧ V*R=R := by
  let V := tag (slice w x.stop y.start)
  have heV : x.color * V = V := by
    dsimp [V]
    rw [slice_concat w x.right_lt.le (hs.trans y.left_lt.le), tag_append, x.rightTag]
    rw [← mul_assoc, x.idem]
  have hVe : V * x.color = V := by
    dsimp [V]
    rw [slice_concat w (x.right_lt.le.trans hs) y.left_lt.le, tag_append, y.leftTag,
      hc, mul_assoc, y.idem]
  refine ⟨heV,hVe,?_,?_⟩
  · change tag (w.take x.start) * V = tag (w.take x.start)
    have h : tag (w.take y.start) = tag (w.take x.start) * (x.color * V) := by
      rw [prefix_split w (x.nonempty.le.trans (x.right_lt.le.trans (hs.trans y.left_lt.le))),
        tag_append, slice_concat w x.nonempty.le (x.right_lt.le.trans (hs.trans y.left_lt.le)),
        tag_append,x.middleTag]
    rw [heV] at h
    exact h.symm.trans hp.symm
  · change V * tag (w.drop x.stop) = tag (w.drop x.stop)
    have h : tag (w.drop x.stop) = V * (y.color * tag (w.drop y.stop)) := by
      calc
        tag (w.drop x.stop) = V * tag (w.drop y.start) := by
          rw [suffix_split w (x.right_lt.le.trans (hs.trans y.left_lt.le)), tag_append]
        _ = V * (y.color * tag (w.drop y.stop)) := by
          rw [suffix_split w y.nonempty.le, tag_append, y.middleTag]
    have h' : tag (w.drop x.stop) = V * tag (w.drop y.stop) := by
      rw [h, ← mul_assoc, ← hc, hVe]
    exact congrArg (fun z => V*z) hz |>.trans h'.symm

omit [Fintype M] in
theorem homogeneous_gap_idem (w : List Alphabet) (x y z : Mark tag w)
    (hxy : x.stop ≤ y.start) (hyz : y.stop ≤ z.start)
    (h12 : tag (slice w x.stop y.start) = tag (slice w x.stop z.start))
    (h23 : tag (slice w y.stop z.start) = tag (slice w x.stop z.start))
    (he : tag (slice w x.stop z.start) * y.color = tag (slice w x.stop z.start)) :
    tag (slice w x.stop z.start) * tag (slice w x.stop z.start) =
      tag (slice w x.stop z.start) := by
  let V := tag (slice w x.stop z.start)
  have hs : V = V * (y.color * V) := by
    dsimp [V]
    nth_rewrite 1 [slice_concat w hxy (y.nonempty.le.trans hyz)]
    nth_rewrite 1 [slice_concat w y.nonempty.le hyz]
    rw [tag_append, tag_append, y.middleTag, h12, h23]
  rw [← mul_assoc, he] at hs
  exact hs.symm

omit tag_append

/-- Fixed-width padded encoding determines every word of length at most B. -/
def encode (B : ℕ) (u : List Alphabet) : Fin B → Option Alphabet :=
  fun i => u[i.val]?

theorem encode_injective_bounded {B : ℕ} {u v : List Alphabet}
    (hu : u.length ≤ B) (hv : v.length ≤ B) (h : encode B u = encode B v) : u = v := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < B
  · exact congrFun h (⟨i,hi⟩ : Fin B)
  · have hu' : u.length ≤ i := hu.trans (Nat.le_of_not_gt hi)
    have hv' : v.length ≤ i := hv.trans (Nat.le_of_not_gt hi)
    simp [hu', hv']

abbrev Key (Alphabet M : Type*) (B : ℕ) := (Fin B → Option Alphabet) × M × M

def markKey (w : List Alphabet) (B : ℕ) (t : Mark tag w) : Key Alphabet M B :=
  (encode B (slice w t.start t.stop), tag (w.take t.start), tag (w.drop t.stop))

omit [Fintype M] in
theorem same_key_iff_core_and_context (w : List Alphabet) (B : ℕ) (x y : Mark tag w)
    (hx : x.stop-x.start ≤ B) (hy : y.stop-y.start ≤ B)
    (h : markKey tag w B x = markKey tag w B y) :
    slice w x.start x.stop = slice w y.start y.stop ∧
      tag (w.take x.start) = tag (w.take y.start) ∧
      tag (w.drop x.stop) = tag (w.drop y.stop) := by
  refine ⟨encode_injective_bounded ?_ ?_ (congrArg Prod.fst h),
    congrArg (fun p => p.2.1) h, congrArg (fun p => p.2.2) h⟩
  · simpa [slice_length w x.nonempty.le (x.right_lt.le.trans x.end_le)] using hx
  · simpa [slice_length w y.nonempty.le (y.right_lt.le.trans y.end_le)] using hy

/-- Select a number of windows whose actual middle word and both support
contexts agree. The denominator is constant in the length of the input. -/
theorem equal_window_types [Fintype Alphabet] (w : List Alphabet) (B k q : ℕ)
    (t : Fin k → Mark tag w) (hw : ∀ i, (t i).stop-(t i).start ≤ B)
    (hq : Fintype.card (Key Alphabet M B) * q ≤ k) :
    ∃ s : Finset (Fin k), s.card = q ∧
      ∀ i ∈ s, ∀ j ∈ s,
        slice w (t i).start (t i).stop = slice w (t j).start (t j).stop ∧
        tag (w.take (t i).start) = tag (w.take (t j).start) ∧
        tag (w.drop (t i).stop) = tag (w.drop (t j).stop) := by
  classical
  let : Nonempty (Key Alphabet M B) := ⟨(fun _ => none, 1, 1)⟩
  let f := fun i => markKey tag w B (t i)
  obtain ⟨a,_,ha⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := (Finset.univ : Finset (Fin k))) (t := (Finset.univ : Finset (Key Alphabet M B)))
    (f := f) (n := q) (by simp) Finset.univ_nonempty (by simpa using hq)
  obtain ⟨s,hs,hcard⟩ := Finset.exists_subset_card_eq ha
  refine ⟨s,hcard,?_⟩
  intro i hi j hj
  have hfi := (Finset.mem_filter.mp (hs hi)).2
  have hfj := (Finset.mem_filter.mp (hs hj)).2
  exact same_key_iff_core_and_context tag w B (t i) (t j) (hw i) (hw j) (hfi.trans hfj.symm)

#print axioms gap_stabilizes
#print axioms homogeneous_gap_idem
#print axioms encode_injective_bounded
#print axioms equal_window_types
#print axioms slice_concat
#print axioms exists_mark
#print axioms many_disjoint_marks
#print axioms prefix_absorbs
#print axioms suffix_absorbs
end BufferedWindows
