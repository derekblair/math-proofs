import MathProofs.DyadicRank.DestinationImages

/-! The two growth decisions are independent. A committed header
contains an absolute end even if its chain crossed several blocks. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Destination
open Arena (Word narrow narrow_ok)
open Packed (HeadCell headWidth dataWidth packHead high directory contents)
open Forward (width)
open Route (Input)
variable {n p : ℕ}

structure Writer (n : ℕ) where
  heads : Buffer (HeadCell n) (headWidth n)
  data : Buffer (Fin n) (dataWidth n)
  peak : Word (width n)

def start (n : ℕ) : Writer n := ⟨empty _ _,empty _ _,narrow _ 0⟩

def commit (w : Writer n) (k : Key n) (r : Row n) : Writer n :=
  let z := BufferStack.observe (width n) w.peak.val r.need.val
  ⟨put w.heads (packHead (n := n) (k,r.data.pos)),r.data,narrow _ z.1⟩

/-- Specification of one streamed job. -/
def emit (w : Writer n) (j : Job n) :=
  commit w j.1 (j.2.foldl accept (beginRow w.data))

theorem emit_spec (w : Writer n) (j : Job n) {hs : List (HeadCell n)} {xs : List (Fin n)}
    (hh : Stores w.heads hs) (hx : Stores w.data xs)
    (hc : hs.length+1 < 2^headWidth n) (hd : xs.length+j.2.length < 2^dataWidth n)
    (ht : j.2.length+1 < 2^width n) :
    let z := emit w j
    Stores z.heads (hs ++ [packHead (n := n) (j.1,narrow _ (xs.length+j.2.length))]) ∧
    Stores z.data (xs ++ j.2) ∧ z.peak.val = max w.peak.val (j.2.length+1) := by
  let r := j.2.foldl accept (beginRow w.data)
  obtain ⟨ha,hb⟩ := row_spec hx j.2 hd ht
  have he : r.data.pos = narrow (dataWidth n) (xs.length+j.2.length) :=
    Fin.ext (ha.cursor.trans (by rw [List.length_append,narrow_ok _ _ hd]))
  have hv : r.need.val = j.2.length+1 := hb
  refine ⟨?_,ha,?_⟩
  · rw [← he]
    exact hh.put _ hc
  · change (narrow (width n) (BufferStack.observe (width n) w.peak.val r.need.val).1).val = _
    rw [hv,BufferStack.observe_spec w.peak.isLt ht]
    exact narrow_ok _ _ (max_lt_iff.mpr ⟨w.peak.isLt,ht⟩)

theorem write_spec (js : List (Job n)) (w : Writer n) (hs : List (HeadCell n)) (xs : List (Fin n))
    (hh : Stores w.heads hs) (hx : Stores w.data xs)
    (hc : hs.length+js.length < 2^headWidth n)
    (hd : xs.length+(contents js).length < 2^dataWidth n)
    (ht : high 0 1 js < 2^width n) :
    let z := js.foldl emit w
    Stores z.heads (hs ++ directory xs.length js) ∧ Stores z.data (xs ++ contents js) ∧
      z.peak.val = max w.peak.val (high 0 1 js) := by
  induction js generalizing w hs xs with
  | nil => simpa [directory,contents,high] using And.intro hh hx
  | cons j js ih =>
    rw [List.length_cons] at hc
    rw [contents,List.length_append] at hd
    rw [high,zero_add,one_mul] at ht
    obtain ⟨ha,hb,hv⟩ := emit_spec w j hh hx (by omega) (by omega) (by omega)
    obtain ⟨ha',hb',hv'⟩ := ih (emit w j) _ _ ha hb
      (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
      (by rw [List.length_append]; omega) (by omega)
    rw [List.foldl_cons]
    refine ⟨?_,?_,hv'.trans ?_⟩
    · simpa only [List.append_assoc,List.cons_append,List.nil_append,List.length_append,
        directory] using ha'
    · simpa only [List.append_assoc,contents] using hb'
    · rw [hv,high,zero_add,one_mul,max_assoc]

structure Written (w : Writer n) (js : List (Job n)) : Prop where
  heads : Stores w.heads (directory 0 js)
  data : Stores w.data (contents js)
  peak : w.peak.val = high 0 1 js

theorem written {N : Input n} {js : List (Job n)} (h : Covers N p js) :
    Written (js.foldl emit (start n)) js := by
  obtain ⟨he,hu⟩ := Packed.lengths_fit N p
  obtain ⟨ha,hb,hv⟩ := write_spec js (start n) [] [] (empty_stores _ _) (empty_stores _ _)
    (by rw [List.length_nil,zero_add,h.count]; exact he)
    (by rw [List.length_nil,zero_add,Packed.contents_eq h]; exact hu) (Forward.high_fit h)
  have hz : (start n).peak.val = 0 := narrow_ok _ _ (by positivity)
  exact ⟨ha,hb,hv.trans (by rw [hz,max_eq_right (Nat.zero_le _)])⟩

end DyadicRank.Sieve.Pinned.Discovery.Destination
