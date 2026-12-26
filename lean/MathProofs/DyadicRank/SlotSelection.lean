import MathProofs.DyadicRank.CandidateIndex
import MathProofs.DyadicRank.Coefficient

/-! Selection in input order. A single row-major address map serves the
overlap cache, the final rectangle and its signed projection. -/
noncomputable section
namespace DyadicRank.Cache
open Arena Finset PrimeTable Sparse Bits
variable {I J : Type} {r c : ℕ}

def address (e : Fin r ≃ I) (f : Fin c ≃ J) :=
  (Equiv.prodCongr e.symm f.symm).trans finProdFinEquiv

def pack (e : Fin r ≃ I) (f : Fin c ≃ J) {α : Type} (m : I → J → α) :=
  Array.ofFn fun k => Function.uncurry m ((address e f).symm k)

def unpack (e : Fin r ≃ I) (f : Fin c ≃ J) {α : Type} (z : α)
    (a : Array α) : Matrix I J α :=
  Matrix.of fun i j => a[((address e f) (i,j)).val]?.getD z

theorem unpack_pack (e : Fin r ≃ I) (f : Fin c ≃ J) {α : Type} (z : α)
    (m : I → J → α) : unpack e f z (pack e f m) = Matrix.of m := by
  ext i j
  simp only [unpack,Matrix.of_apply,pack,Array.getElem?_ofFn,
    dite_eq_left ((address e f) (i,j)).isLt,Option.getD_some,Fin.eta,Equiv.symm_apply_apply]
  rfl

theorem pack_total [Fintype I] [Fintype J] (e : Fin r ≃ I) (f : Fin c ≃ J)
    (m : I → J → Arena.Sum) (g : Arena.Sum → ℕ) :
    total g (pack e f m) = ∑ i, ∑ j, g (m i j) := by
  simp only [total,pack,Array.toList_ofFn,List.map_ofFn,List.sum_ofFn]
  rw [← Fintype.sum_prod_type' (fun i j => g (m i j))]
  exact Equiv.sum_comp (address e f).symm (fun p => g (m p.1 p.2))

def decode (e : Fin r ≃ I) (f : Fin c ≃ J) {b : ℕ} (a : Words b) :=
  (unpack e f (narrow b 0) a).map fun u => (u.val : ℤ)

theorem decode_pack (e : Fin r ≃ I) (f : Fin c ≃ J) (m : I → J → Arena.Sum)
    (b : ℕ) (h : ∀ i j, (m i j).value < 2^b) :
    decode e f (encode b (pack e f m)) = Matrix.of fun i j => ((m i j).value : ℤ) := by
  ext i j
  simp only [decode,Matrix.map_apply,unpack,Matrix.of_apply,encode,pack,
    Array.map_ofFn,Array.getElem?_ofFn,dite_eq_left ((address e f) (i,j)).isLt,
    Option.getD_some,Fin.eta,Equiv.symm_apply_apply,Function.comp_apply,
    Function.uncurry_apply_pair,narrow_ok _ _ (h _ _)]

variable [DecidableEq I] [Fintype I] {W n : ℕ} {a : I → I → Arena.Sum}

def ballot (ps : List ℕ) (W : ℕ) (s : Finset I) (m : Matrix s s ℤ) :=
  let t := Bits.trials (wordWidth (Fintype.card I) W) (bits W) m
    (ps.take (request s.card W))
  (t.1.image Subtype.val,t.2)

structure Selected (I : Type) where
  ids : Array I
  nodup : ids.toList.Nodup
  reads : ℕ
  adder : ℕ
  algebra : ℕ
  tests : ℕ

def result (z : Selected I) : Run I := ⟨keys z.ids,z.reads,z.adder,z.algebra⟩

def selectBatch (ps : List ℕ) (W : ℕ) (a : I → I → Arena.Sum) (v : Array I)
    (h : v.toList.Nodup) : Selected I :=
  let e := positions v h
  let z := pack e e (fun i j => a i.val j.val)
  let t := ballot ps W (keys v) (decode e e (encode (bits W) z))
  ⟨(v.toList.filter (· ∈ t.1)).toArray, by simpa using h.filter (fun i => decide (i ∈ t.1)),
    total Arena.Sum.reads z,total Arena.Sum.columns z,t.2,0⟩

omit [Fintype I] in
theorem retain (v : Array I) (s : Finset I) (hs : s ⊆ keys v) :
    keys (v.toList.filter (· ∈ s)).toArray = s := by
  ext i
  simp only [keys,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun hi => ⟨List.mem_toFinset.mp (hs hi),hi⟩⟩

theorem batch_spec (ha : Valid W a) (hn : Fintype.card I ≤ n)
    (v : Array I) (h : v.toList.Nodup) :
    result (selectBatch (bank n W).1 W a v h) = batch W a (keys v) := by
  let e := positions v h
  let m := fun i j : keys v => a i.val j.val
  have hg (g : Arena.Sum → ℕ) : total g (pack e e m) = box a g (keys v) (keys v) :=
    (pack_total e e m g).trans ((total_eq m g).symm.trans (square_total a _ g))
  have ht (i j : keys v) : (m i j).value < 2^bits W :=
    (Nat.lt_succ_of_le (ha.small _ _)).trans_le (Nat.le_pow_clog (by decide) _)
  have hb (M : Matrix (keys v) (keys v) ℤ) :
      (ballot (bank n W).1 W (keys v) M).1 ⊆ keys v := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property
  simp only [selectBatch,result]
  rw [retain _ _ (hb _),hg,hg,decode_pack e e m _ ht]
  simp only [ballot,bank_eq _ _ _ ((card_le_univ (keys v)).trans hn)]
  rfl

def selectTree (ps : List ℕ) (W : ℕ) (a : I → I → Arena.Sum) : ℕ → List I → Selected I
  | 0, vs =>
    let t := selectBatch ps W a (uniqueIds vs).1.toArray
      (by simpa using (unique_spec vs).1)
    { t with tests := (uniqueIds vs).2 }
  | d+1, vs =>
    let l := selectTree ps W a d (left vs)
    let r := selectTree ps W a d (right vs)
    let u := mergeIds l.ids r.ids
    let t := selectBatch ps W a u.1 (merge_spec _ _).1
    ⟨t.ids,t.nodup,t.reads+(l.reads+r.reads),t.adder+(l.adder+r.adder),
      t.algebra+(l.algebra+r.algebra),u.2+(l.tests+r.tests)⟩

theorem tree_spec (ha : Valid W a) (hn : Fintype.card I ≤ n) (d : ℕ) (vs : List I) :
    result (selectTree (bank n W).1 W a d vs) = execute W a d vs := by
  induction d generalizing vs with
  | zero =>
    rw [selectTree,execute]
    exact (batch_spec ha hn _ (by simpa using (unique_spec vs).1 :
      (uniqueIds vs).1.toArray.toList.Nodup)).trans (by simp [keys,(unique_spec vs).2.1])
  | succ d ih =>
    rw [selectTree,execute,← ih,← ih]
    have ht := batch_spec ha hn
    unfold result at ht
    simp only [result,← (merge_spec _ _).2.1]
    rw [← ht _ (merge_spec _ _).1]


open Route
variable {h : Heap n} {p : ℕ} {N : Input n} {xs ys : List (Fin n)}

def panelSelection (h : Heap n) (p : ℕ) (xs : List (Fin n)) :=
  let o := listing xs.toFinset
  selectTree (shared n) (limit (Fin n)) (field h p xs) (depth o) o.vertices

theorem panel_result (t : Index h p (panel N xs ys).1) :
    extend (field h p xs) (result (panelSelection h p xs)) = directed h p xs := by
  have hn : Fintype.card xs.toFinset ≤ n := by
    rw [Fintype.card_coe]
    simpa using card_le_univ xs.toFinset
  simp only [panelSelection,shared,tree_spec (field_valid t) hn]
  rfl

def rowOrder (xs : List (Fin n)) :=
  let v := (uniqueIds xs).1.toArray
  (positions v (by simpa [v] using (unique_spec xs).1)).trans
    (Equiv.cast (congrArg (fun s : Set (Fin n) => ↥s) (show (keys v : Set (Fin n)) = ↑xs.toFinset by
      simp [v,keys,(unique_spec xs).2.1])))

def winnerOrder (z : Selected I) := positions z.ids z.nodup

def rectangleCells (h : Heap n) (p : ℕ) (xs : List (Fin n)) (z : Selected xs.toFinset) :=
  pack (rowOrder xs) (winnerOrder z) (fun i j => field h p xs i j.val)

def rectangleWords (h : Heap n) (p : ℕ) (xs : List (Fin n)) (z : Selected xs.toFinset) :=
  encode (bits (limit (Fin n))) (rectangleCells h p xs z)

def slotBoard (h : Heap n) (p : ℕ) (xs : List (Fin n)) (z : Selected xs.toFinset) :
    Board n xs.toFinset :=
  let m := decode (rowOrder xs) (winnerOrder z) (rectangleWords h p xs z)
  let g := restrictRows (keys z.ids) m
  let b := spanBits n (keys z.ids).card
  ⟨z.ids,bias b g.det,pack (rowOrder xs) (winnerOrder z) (fun i j => bias b ((m*g.adjugate) i j))⟩

def readBoard (xs : List (Fin n)) (z : Selected xs.toFinset) {b : ℕ} (u : Words (b+1)) :=
  (unpack (rowOrder xs) (winnerOrder z) (bias b 0) u).map readInt

theorem rectangleWords_eq (t : Index h p (panel N xs ys).1) (z : Selected xs.toFinset) :
    decode (rowOrder xs) (winnerOrder z) (rectangleWords h p xs z) =
      Sparse.cross (support N xs.toFinset ys.toFinset) (keys z.ids) := by
  unfold rectangleWords rectangleCells
  rw [decode_pack (rowOrder xs) (winnerOrder z) (fun i j => field h p xs i j.val)
    (bits (limit (Fin n))) (fun i j => (Nat.lt_succ_of_le
      ((field_valid t).small i j.val)).trans_le (Nat.le_pow_clog (by decide) _))]
  ext i j
  exact (field_overlap t i j.val).1

theorem slotBoard_spec (t : Index h p (panel N xs ys).1) :
    let z := panelSelection h p xs
    let u := slotBoard h p xs z
    let R := support N xs.toFinset ys.toFinset
    keys z.ids = (plan R (listing xs.toFinset)).ids ∧
    readInt u.divisor = (gram R (keys z.ids)).det ∧
    readBoard xs z u.coeffs = table R (keys z.ids) := by
  refine ⟨(congrArg Run.ids (panel_result t)).trans
    ((directed_spec t).1.trans (selectPanel_spec N xs ys).1),?_⟩
  generalize panelSelection h p xs = z
  let R := support N xs.toFinset ys.toFinset
  have hm := rectangleWords_eq t z
  simp only [slotBoard,hm,readBoard,unpack_pack,table_eq]
  refine ⟨bias_ok _ _ (det_lt R _),?_⟩
  ext i j
  exact bias_ok _ _ (num_lt R _ i j)


omit [Fintype I] in
theorem key_count (v : Array I) (hv : v.toList.Nodup) :
    (keys v).card = v.size := by simp [keys,List.toFinset_card_of_nodup hv]

omit [Fintype I] in
theorem merge_tests (l r : Selected I) :
    (mergeIds l.ids r.ids).2 ≤ 2 * (keys (mergeIds l.ids r.ids).1).card ^ 2 := by
  obtain ⟨_,he,hc⟩ := merge_spec l.ids r.ids
  have hl := card_le_card (subset_union_left (s₁ := keys l.ids) (s₂ := keys r.ids))
  have hr := card_le_card (subset_union_right (s₁ := keys l.ids) (s₂ := keys r.ids))
  rw [key_count _ l.nodup] at hl
  rw [key_count _ r.nodup] at hr
  rw [he]
  have hs := Nat.pow_le_pow_left (show l.ids.size + r.ids.size ≤
    2*(keys l.ids ∪ keys r.ids).card by omega) 2
  nlinarith

theorem batch_reads (ha : Valid W a) (ps : List ℕ) (v : Array I) (hv : v.toList.Nodup) :
    (keys v).card^2 ≤ (selectBatch ps W a v hv).reads := by
  let m := fun i j : keys v => a i.val j.val
  simp only [selectBatch,pack_total,pow_two]
  rw [← total_eq m,show fetch m = square a (keys v) from rfl,square_total]
  exact box_ge ha _ _

theorem tree_tests (ha : Valid W a) (ps : List ℕ) (d : ℕ) (vs : List I) (hv : vs.Nodup) :
    let t := selectTree ps W a d vs
    t.tests ≤ 2*t.reads := by
  induction d generalizing vs with
  | zero =>
    have h := batch_reads ha ps (uniqueIds vs).1.toArray (by simpa using (unique_spec vs).1)
    rw [show keys (uniqueIds vs).1.toArray = vs.toFinset by
      simp [keys,(unique_spec vs).2.1],List.toFinset_card_of_nodup hv] at h
    simp only [selectTree]
    have hc := (unique_spec vs).2.2.2
    omega
  | succ d ih =>
    simp only [selectTree,Nat.mul_add]
    refine Nat.add_le_add ((merge_tests _ _).trans (Nat.mul_le_mul_left _ (batch_reads ha ps _ _)))
      (Nat.add_le_add (ih (left vs) hv.take) (ih (right vs) hv.drop))

end DyadicRank.Cache
