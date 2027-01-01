import MathProofs.DyadicRank.PrimeImage
import MathProofs.DyadicRank.TemplateSize
import MathProofs.DyadicRank.WalkLayout

/-! One directory and one concatenation of the discovered buckets.
A header carries only the exclusive end. Its predecessor supplies
the start, initially zero. Both cursors can represent the final end. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Packed
open Arena (Word narrow)
open Radix.PrimeTape (concatWord splitWord split_concat)
open Cache.Slots.Deferred (cursorWidth Segment)
open Route (Input)
open Finset
variable {n p : ℕ} {N : Input n} {js : List (Job n)}

def headWidth (n : ℕ) := 2*cursorWidth n
def dataWidth (n : ℕ) := 3*cursorWidth n
def headBits (n : ℕ) := 2*cursorWidth n + dataWidth n

abbrev Header (n : ℕ) := Key n × Word (dataWidth n)

theorem vertex_fit (n : ℕ) : n < 2^cursorWidth n :=
  Nat.le_pow_clog (by decide : 1 < 2) (n+1)

/-- Endpoint validity travels as a proof. The low field contains the
absolute end and the next two fields contain the second and first IDs. -/
def fields (n : ℕ) (z : Word (headBits n)) :=
  let a := splitWord (2*cursorWidth n) (dataWidth n) z
  let xy := Arena.decode (cursorWidth n) a.1
  (xy.2,xy.1,a.2)

def headWord (h : Header n) : Word (headBits n) :=
  concatWord (Arena.encode (cursorWidth n) (h.1.2.val,h.1.1.val)) h.2

theorem fields_headWord (h : Header n) :
    fields n (headWord h) = (h.1.1.val,h.1.2.val,h.2) := by
  have he := Arena.decode_encode (cursorWidth n) (h.1.2.val,h.1.1.val)
    (h.1.2.isLt.trans (vertex_fit n)) (h.1.1.isLt.trans (vertex_fit n))
  simp only [fields,headWord,split_concat,he]

abbrev HeadCell (n : ℕ) := { z : Word (headBits n) //
  (fields n z).1 < n ∧ (fields n z).2.1 < n }

def packHead (h : Header n) : HeadCell n :=
  ⟨headWord h,by rw [fields_headWord]; exact ⟨h.1.1.isLt,h.1.2.isLt⟩⟩

def unpackHead (z : HeadCell n) : Header n :=
  let f := fields n z.val
  ((⟨f.1,z.property.1⟩,⟨f.2.1,z.property.2⟩),f.2.2)

theorem unpack_packHead (h : Header n) : unpackHead (packHead h) = h := by
  refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) ?_
  · change (fields n (headWord h)).1 = _
    rw [fields_headWord]
  · change (fields n (headWord h)).2.1 = _
    rw [fields_headWord]
  · change (fields n (headWord h)).2.2 = _
    rw [fields_headWord]

structure Table (n : ℕ) where
  headers : Array (HeadCell n)
  images : Array (Fin n)

/-- Specifications only. Neither list is intermediate storage. -/
def directory : ℕ → List (Job n) → List (HeadCell n)
  | _, [] => []
  | d, j::ts =>
    let e := d+j.2.length
    packHead (n := n) (j.1,narrow (dataWidth n) e) :: directory e ts

def contents : List (Job n) → List (Fin n)
  | [] => []
  | j::ts => j.2 ++ contents ts

theorem directory_length (d : ℕ) (ts : List (Job n)) :
    (directory d ts).length = ts.length := by
  induction ts generalizing d with
  | nil => rfl
  | cons j ts ih => simp only [directory,List.length_cons,ih]

theorem contents_length (ts : List (Job n)) :
    (contents ts).length = (ts.map fun j => j.2.length).sum := by
  induction ts with
  | nil => rfl
  | cons j ts ih => rw [contents,List.length_append,ih,List.map_cons,List.sum_cons]

def imageCount (N : Input n) (p : ℕ) :=
  if p = 0 then 0 else ∑ t ∈ eligible N p, (allowed N t.1 t.2).card

theorem contents_eq (h : Covers N p js) : (contents js).length = imageCount N p := by
  rw [contents_length,imageCount]
  by_cases hp : p = 0
  · rw [ite_eq_left hp]
    have he : (js.map fun j => j.2.length).sum = ∑ _t ∈ eligible N p, (0 : ℕ) := by
      refine h.sum _ _ ?_
      intro j hj
      have hz := (h.data j hj).2
      rw [ite_eq_left hp] at hz
      rw [hz,List.length_nil]
    rw [he,Finset.sum_const_zero]
  · rw [ite_eq_right hp]
    exact h.image_count (Nat.pos_of_ne_zero hp)

theorem counts_order (N : Input n) (p : ℕ) :
    (eligible N p).card ≤ n*n ∧ imageCount N p ≤ n*n*n := by
  have he : (eligible N p).card ≤ n*n := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using card_le_univ (eligible N p)
  have hu : imageCount N p ≤ n*n*n := by
    rw [imageCount]
    split
    · exact Nat.zero_le _
    · calc
        _ ≤ ∑ _t ∈ eligible N p, n := by
          refine sum_le_sum fun t _ => ?_
          simpa only [Fintype.card_fin] using card_le_univ (allowed N t.1 t.2)
        _ ≤ _ := by
          rw [sum_const,Nat.nsmul_eq_mul]
          exact Nat.mul_le_mul_right n he
  exact ⟨he,hu⟩

theorem order_fit (n : ℕ) : n*n < 2^headWidth n ∧ n*n*n < 2^dataWidth n := by
  constructor
  · rw [headWidth,mul_comm 2,pow_mul]
    simpa only [pow_two] using Nat.pow_lt_pow_left (vertex_fit n) (by decide : 2 ≠ 0)
  · rw [dataWidth,mul_comm 3,pow_mul]
    simpa only [pow_three,mul_assoc] using Nat.pow_lt_pow_left (vertex_fit n) (by decide : 3 ≠ 0)

theorem lengths_fit (N : Input n) (p : ℕ) :
    (eligible N p).card < 2^headWidth n ∧ imageCount N p < 2^dataWidth n := by
  obtain ⟨he,hu⟩ := counts_order N p
  exact ⟨he.trans_lt (order_fit n).1,hu.trans_lt (order_fit n).2⟩

theorem counts_degree (N : Input n) (hp : 0 < p) :
    (eligible N p).card ≤ walks N / p ∧ imageCount N p ≤ walks N := by
  rw [imageCount,ite_eq_right hp.ne']
  refine ⟨(Nat.le_div_iff_mul_le hp).mpr ?_,images_le_walks N p⟩
  calc
    _ = ∑ _t ∈ eligible N p, p := by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ ∑ t ∈ eligible N p, (allowed N t.1 t.2).card :=
      sum_le_sum fun _ ht => (mem_filter.mp ht).2.2
    _ ≤ _ := images_le_walks N p

def payloadBits (n e u : ℕ) := e*headBits n + u*cursorWidth n

theorem payload_degree (N : Input n) (hp : 0 < p) :
    payloadBits n (eligible N p).card (imageCount N p) ≤
      payloadBits n (walks N / p) (walks N) := by
  obtain ⟨he,hu⟩ := counts_degree N hp
  exact Nat.add_le_add (Nat.mul_le_mul_right _ he) (Nat.mul_le_mul_right _ hu)

structure Holds (a : Table n) (ts : List (Job n)) : Prop where
  heads : Segment (headWidth n) a.headers 0 (directory 0 ts)
  data : Segment (dataWidth n) a.images 0 (contents ts)
  jobs : a.headers.size = ts.length
  used : a.images.size = (contents ts).length

theorem holds_of_lists {a : Table n} (h : Covers N p js)
    (hh : a.headers.toList = directory 0 js) (hi : a.images.toList = contents js) :
    Holds a js := by
  obtain ⟨he,hu⟩ := lengths_fit N p
  constructor
  · refine ⟨by rw [zero_add,directory_length,h.count]; exact he,?_⟩
    intro i _
    rw [zero_add,← hh]
    simp
  · refine ⟨by rw [zero_add,contents_eq h]; exact hu,?_⟩
    intro i _
    rw [zero_add,← hi]
    simp
  · simpa [directory_length] using congrArg List.length hh
  · simpa using congrArg List.length hi

end DyadicRank.Sieve.Pinned.Discovery.Packed
