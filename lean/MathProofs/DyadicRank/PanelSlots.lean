import MathProofs.DyadicRank.PanelEngine
import MathProofs.DyadicRank.SlotArchive

/-! Transport a positional ballot to a batch of original archive keys. -/
noncomputable section
namespace DyadicRank.Cache
open Matrix Finset Sparse PrimeTable Arena
variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype J] {d : ℕ}

def transport {s : Finset I} (e : Fin d ≃ ↥s) (t : Finset (Fin d)) :=
  t.image fun i => (e i).val

/-- A flag read and a reserved key read/write pair at each slot. -/
def gather (a : ℕ) (key : Fin d → I) (t : Finset (Fin d)) :
    List (Fin d) → List I × ℕ
  | [] => ([],0)
  | i::is =>
    let z := gather a key t is
    (if i ∈ t then key i::z.1 else z.1,2*a+1+z.2)

theorem gather_spec (a : ℕ) {s : Finset I} (e : Fin d ≃ ↥s)
    (t : Finset (Fin d)) (l : List (Fin d)) :
    gather a (fun i => (e i).val) t l =
      ((l.map fun i => (e i).val).filter (· ∈ transport e t),l.length*(2*a+1)) := by
  induction l with
  | nil => simp [gather]
  | cons i l ih =>
    have h : (e i).val ∈ transport e t ↔ i ∈ t := by
      constructor
      · intro hi
        obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hi
        exact e.injective (Subtype.ext he) ▸ hj
      · exact fun hi => Finset.mem_image_of_mem _ hi
    by_cases hi : i ∈ t <;> simp [gather,ih,h,hi,Nat.succ_mul,Nat.add_comm]

theorem gather_array (a : ℕ) (v : Array I) (hv : v.toList.Nodup)
    (t : Finset (Fin v.size)) :
    gather a (fun i => v[i.val]) t (List.finRange v.size) =
      (v.toList.filter (· ∈ transport (positions v hv) t),v.size*(2*a+1)) := by
  have h : (List.finRange v.size).map (fun i => (positions v hv i).val) = v.toList := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [positions]
  rw [show (fun i : Fin v.size => v[i.val]) = (fun i => (positions v hv i).val) by funext i; simp [positions]]
  simpa only [h,List.length_finRange] using gather_spec a (positions v hv) t (List.finRange v.size)

theorem transport_basis (R : I → Finset J) {s : Finset I} (e : Fin d ≃ ↥s)
    (t : Finset (Fin d))
    (hc : t.card = (Pivot.over ℚ ((gram R s).submatrix e e)).rank)
    (hr : (Pivot.rows (Pivot.over ℚ ((gram R s).submatrix e e)) t).rank =
      (Pivot.over ℚ ((gram R s).submatrix e e)).rank) :
    BasisFor R s (transport e t) := by
  let U := Pivot.rows (Sparse.data R) s
  let u := transport e t
  have hs : u ⊆ s := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact (e j).property
  have hcard : u.card = t.card :=
    card_image_of_injective _ (Subtype.val_injective.comp e.injective)
  have hg : Pivot.over ℚ ((gram R s).submatrix e e) = (U * Uᵀ).submatrix e e :=
    congrArg (fun M => Matrix.submatrix M e e) (gram_rat R s)
  rw [hg,rank_submatrix,rank_self_mul_transpose] at hc hr
  refine ⟨hs,hcard.trans hc,?_⟩
  let f : t → u := fun i => ⟨(e i.val).val,mem_image_of_mem _ i.property⟩
  have hx : Pivot.rows ((U * Uᵀ).submatrix e e) t =
      (Pivot.rows (Sparse.data R) u).submatrix f id * Uᵀ.submatrix id e := by
    ext i j
    simp only [Pivot.rows,submatrix_apply,Matrix.mul_apply]
    rfl
  rw [hx] at hr
  have hb : U.rank ≤ (Pivot.rows (Sparse.data R) u).rank :=
    hr.ge.trans ((rank_mul_le_left _ _).trans (rank_submatrix_le _ _ _))
  rw [rank_eq_finrank_span_row,rank_eq_finrank_span_row] at hb
  exact Submodule.eq_of_le_of_finrank_le (Sparse.monotone _ hs) hb

def slotVote (ps : List ℕ) (W : ℕ) (v : Array I) (hv : v.toList.Nodup)
    (M : Matrix (keys v) (keys v) ℤ) : Selected I :=
  let e := positions v hv
  let z := PanelVote.run (Bits.wordWidth v.size W) (bits W) (M.submatrix e e)
    (ps.take (request v.size W))
  let u := gather (bits W) (fun i : Fin v.size => v[i.val]) z.1 (List.finRange v.size)
  ⟨u.1.toArray,by
    rw [show u = _ from gather_array (bits W) v hv z.1]
    simpa using hv.filter (fun i => decide (i ∈ transport e z.1)),
    0,0,z.2,v.size⟩

theorem slotVote_spec (R : I → Finset J) (v : Array I) (hv : v.toList.Nodup)
    (n : ℕ) (hn : v.size ≤ n) :
    let W := limit J
    let b := Bits.wordWidth v.size W
    let z := slotVote (bank n W).1 W v hv (gram R (keys v))
    BasisFor R (keys v) (keys z.ids) ∧
      z.algebra = rounds v.size W * (PanelVote.overhead v.size b (bits W) +
        (2*v.size+1)*PanelVote.width v.size) := by
  let W := limit J
  let e := positions v hv
  let A := (gram R (keys v)).submatrix e e
  let ps := moduli 1 (Gram.cap v.size W)
  have ha (i j) : |A i j| ≤ (W : ℤ) := gram_bound R _ (e i) (e j)
  have hk (i j) : (A i j).natAbs < 2^bits W := by
    have h := ha i j
    rw [← Int.natCast_natAbs] at h
    exact (Nat.lt_succ_of_le (show (A i j).natAbs ≤ W by omega)).trans_le
      (Nat.le_pow_clog (by decide) _)
  have hp (p) (h : p ∈ ps) : p.Prime ∧ p ≤ 2^Bits.wordWidth v.size W :=
    ⟨((moduli_spec 1 _ Nat.one_pos).2.2.1 p h).1,Bits.prime_fits _ _ _ _ le_rfl h⟩
  have he := PanelVote.run_ok A hk ps hp
  obtain ⟨hc,hr⟩ := PanelVote.rational A W (le_max_left _ _) ha hk
  have ht := transport_basis R e _ hc hr
  simp only [slotVote,gather_array (bits (limit J)) v hv,bank_eq _ _ _ hn]
  unfold A e ps W at he
  rw [he]
  dsimp only
  rw [retain _ _ ht.subset]
  exact ⟨ht,rfl⟩

open Route
variable {n p : ℕ} {h : Heap n} {xs ys : List (Fin n)} {N : Input n}

def panelBatch (h : Heap n) (p : ℕ) (xs : List (Fin n))
    (v : Array xs.toFinset) (hv : v.toList.Nodup) : Selected xs.toFinset :=
  let e := positions v hv
  let z := pack e e (fun i j => field h p xs i.val j.val)
  let W := limit (Fin n)
  let t := if v.size = 0 then (⟨v,hv,0,0,0,0⟩ : Selected xs.toFinset) else
    slotVote (shared n) W v hv (decode e e (encode (bits W) z))
  let fee := if v.size = 0 then 0 else
    ((shared n).take (request v.size W)).length * PanelVote.inverseFee v.size W
  ⟨t.ids,t.nodup,total Arena.Sum.reads z,total Arena.Sum.columns z,t.algebra + fee,v.size⟩

theorem panelBatch_spec (t : Index h p (panel N xs ys).1)
    (v : Array xs.toFinset) (hv : v.toList.Nodup) :
    BasisFor (support N xs.toFinset ys.toFinset) (keys v)
      (keys (panelBatch h p xs v hv).ids) ∧
    (panelBatch h p xs v hv).algebra = if v.size = 0 then 0 else
      rounds v.size (limit (Fin n)) * PanelVote.voteFee v.size (limit (Fin n)) := by
  let e := positions v hv
  let m := fun i j : keys v => field h p xs i.val j.val
  have hn : v.size ≤ n := by
    rw [← key_count v hv]
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_coe]
    simpa using card_le_univ xs.toFinset
  have he : decode e e (encode (bits (limit (Fin n))) (pack e e m)) =
      gram (support N xs.toFinset ys.toFinset) (keys v) := by
    rw [decode_pack e e m (bits (limit (Fin n))) (fun i j => (Nat.lt_succ_of_le
      ((field_valid t).small i.val j.val)).trans_le (Nat.le_pow_clog (by decide) _))]
    ext i j
    exact (field_overlap t i.val j.val).1
  by_cases hz : v.size = 0
  · have hk : keys v = ∅ := card_eq_zero.mp ((key_count v hv).trans hz)
    have hb := keep_spec (support N xs.toFinset ys.toFinset) (keys v)
    have hu : keep (support N xs.toFinset ys.toFinset) (keys v) = keys v := by
      ext i
      exact ⟨fun hi => hb.subset hi,fun hi => by rw [hk] at hi; simp at hi⟩
    rw [hu] at hb
    constructor
    · simpa only [panelBatch,ite_eq_left hz] using hb
    · simp [panelBatch,hz]
  · simp only [panelBatch,ite_eq_right hz]
    rw [he]
    obtain ⟨hb,hc⟩ := slotVote_spec (support N xs.toFinset ys.toFinset) v hv n hn
    refine ⟨hb,?_⟩
    unfold shared
    rw [hc,bank_eq n _ _ hn]
    exact (Nat.mul_add _ _ _).symm

theorem panelBatch_basis (t : Index h p (panel N xs ys).1)
    (v : Array xs.toFinset) (hv : v.toList.Nodup) :
    BasisFor (support N xs.toFinset ys.toFinset) (keys v)
      (keys (panelBatch h p xs v hv).ids) :=
  (panelBatch_spec t v hv).1

def panelTree (h : Heap n) (p : ℕ) (xs : List (Fin n)) :
    ℕ → List xs.toFinset → Selected xs.toFinset
  | 0,vs =>
    let u := uniqueIds vs
    let z := panelBatch h p xs u.1.toArray (by simpa using (unique_spec vs).1)
    { z with tests := u.2+z.tests }
  | d+1,vs =>
    let a := panelTree h p xs d (left vs)
    let b := panelTree h p xs d (right vs)
    let u := mergeIds a.ids b.ids
    let z := panelBatch h p xs u.1 (merge_spec _ _).1
    ⟨z.ids,z.nodup,z.reads+a.reads+b.reads,z.adder+a.adder+b.adder,
      z.algebra+a.algebra+b.algebra,u.2+z.tests+a.tests+b.tests⟩

theorem panelTree_basis (t : Index h p (panel N xs ys).1)
    (d : ℕ) (vs : List xs.toFinset) :
    BasisFor (support N xs.toFinset ys.toFinset) vs.toFinset
      (keys (panelTree h p xs d vs).ids) := by
  induction d generalizing vs with
  | zero =>
    have hz := panelBatch_basis t (uniqueIds vs).1.toArray
      (by simpa using (unique_spec vs).1)
    rw [show keys (uniqueIds vs).1.toArray = vs.toFinset by
      simp [keys,(unique_spec vs).2.1]] at hz
    exact hz
  | succ d ih =>
    let a := panelTree h p xs d (left vs)
    let b := panelTree h p xs d (right vs)
    have hz := panelBatch_basis t _ (merge_spec a.ids b.ids).1
    simp only [(merge_spec a.ids b.ids).2.1] at hz
    have hu := Sparse.merge (ih (left vs)) (ih (right vs))
    rw [Sparse.partition] at hu
    have hk := keep_spec (support N xs.toFinset ys.toFinset) (keys a.ids ∪ keys b.ids)
    refine ⟨hz.subset.trans ?_,hz.size.trans (hk.size.symm.trans hu.size),
      hz.spans.trans (hk.spans.symm.trans hu.spans)⟩
    rw [← Sparse.partition vs]
    exact union_subset_union (ih _).subset (ih _).subset

namespace Slots
open Hier

def chosen (h : Heap n) (p : ℕ) (xs : List (Fin n)) :=
  let o := listing xs.toFinset
  panelTree h p xs (depth o) o.vertices

def store (h : Heap n) (p : ℕ) (xs : List (Fin n)) : Panel xs :=
  let z := chosen h p xs
  let u := slotBoard h p xs z
  ⟨z,u.divisor,u.coeffs⟩

theorem board_read (t : Index h p (panel N xs ys).1) (z : Selected xs.toFinset) :
    let u := slotBoard h p xs z
    let R := support N xs.toFinset ys.toFinset
    readInt u.divisor = (gram R (keys z.ids)).det ∧
      readBoard xs z u.coeffs = table R (keys z.ids) := by
  let R := support N xs.toFinset ys.toFinset
  have hm := rectangleWords_eq t z
  simp only [slotBoard,hm,readBoard,unpack_pack,table_eq]
  refine ⟨bias_ok _ _ (det_lt R _),?_⟩
  ext i j
  exact bias_ok _ _ (num_lt R _ i j)

theorem store_spec (t : Index h p (panel N xs ys).1) :
    let u := store h p xs
    let s := keys u.z.ids
    let R := support N xs.toFinset ys.toFinset
    BasisFor R univ s ∧ readInt u.divisor = (gram R s).det ∧
      readBoard xs u.z u.coeffs = table R s := by
  let o := listing xs.toFinset
  have ht := panelTree_basis t (depth o) o.vertices
  rw [o.covers] at ht
  refine ⟨ht,?_⟩
  exact board_read t (chosen h p xs)

end Slots
end DyadicRank.Cache
