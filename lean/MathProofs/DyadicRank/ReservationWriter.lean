import MathProofs.DyadicRank.ReservationBuffer

/-! A single length addition per chain supplies the peak observer.
The chain loop writes images at successive reserved addresses.
Only after the loop does the writer commit the exclusive end. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Reservation
open Arena (Word narrow narrow_ok)
open Packed (HeadCell headWidth dataWidth directory contents high packHead)
open Cache.Slots.Deferred (advance advance_spec)
open Scratch (Buffer put reset)
open Forward (width)
variable {n : ℕ}

structure Writer (n : ℕ) where
  heads : Buffer (HeadCell n) (headWidth n)
  data : Buffer (Fin n) (dataWidth n)
  peak : Word (width n)

def start (a : Banks n) : Writer n :=
  ⟨reset _ a.table.headers,reset _ a.table.images,narrow _ 0⟩

def commit (w : Writer n) (k : Key n) (d : ℕ) (r : Buffer (Fin n) (dataWidth n)) : Writer n :=
  let need := (advance (width n) d 1).1
  let z := BufferStack.observe (width n) w.peak.val need.val
  ⟨put w.heads (packHead (n := n) (k,r.pos)),r,narrow _ z.1⟩

def emit (w : Writer n) (j : Job n) :=
  commit w j.1 j.2.length (j.2.foldl put w.data)

def writer (n : ℕ) : Destination.Port n (Writer n) where
  send w k a d i := commit w k d.val (Linked.foldChain put a d i w.data)
  emit := Reservation.emit
  agrees := by
    intro w k a d i xs hc hd
    simp only [Linked.foldChain_spec put hc d hd w.data,hd,Reservation.emit]

variable {a : Banks n} {hs : List (HeadCell n)} {xs : List (Fin n)}

theorem emit_spec (w : Writer n) (j : Job n)
    (hh : Prefix a.table.headers w.heads hs) (hx : Prefix a.table.images w.data xs)
    (hc : hs.length+1 ≤ a.table.headers.size)
    (hd : xs.length+j.2.length ≤ a.table.images.size) (ht : j.2.length+1 < 2^width n) :
    let z := emit w j
    Prefix a.table.headers z.heads (hs ++ [packHead (n := n) (j.1,narrow _ (xs.length+j.2.length))]) ∧
    Prefix a.table.images z.data (xs ++ j.2) ∧ z.peak.val = max w.peak.val (j.2.length+1) := by
  have hr := hx.append a.data j.2 hd
  have he : (j.2.foldl put w.data).pos = narrow (dataWidth n) (xs.length+j.2.length) :=
    Fin.ext (hr.cursor.trans (by rw [List.length_append,narrow_ok _ _ (hd.trans_lt a.data)]))
  refine ⟨?_,hr,?_⟩
  · rw [← he]
    exact hh.store a.heads _ hc
  · simp only [emit,commit,(advance_spec ht).2,BufferStack.observe_spec w.peak.isLt ht]
    exact narrow_ok _ _ (max_lt_iff.mpr ⟨w.peak.isLt,ht⟩)

theorem write_spec (js : List (Job n)) (w : Writer n)
    (hh : Prefix a.table.headers w.heads hs) (hx : Prefix a.table.images w.data xs)
    (hc : hs.length+js.length ≤ a.table.headers.size)
    (hd : xs.length+(contents js).length ≤ a.table.images.size)
    (ht : high 0 1 js < 2^width n) :
    let z := js.foldl emit w
    Prefix a.table.headers z.heads (hs ++ directory xs.length js) ∧
    Prefix a.table.images z.data (xs ++ contents js) ∧
    z.peak.val = max w.peak.val (high 0 1 js) := by
  induction js generalizing w hs xs with
  | nil => simpa [directory,contents,high] using And.intro hh hx
  | cons j js ih =>
    rw [List.length_cons] at hc
    rw [contents,List.length_append] at hd
    rw [high,zero_add,one_mul] at ht
    obtain ⟨ha,hb,hv⟩ := emit_spec (a := a) w j hh hx (by omega) (by omega) (by omega)
    obtain ⟨ha',hb',hv'⟩ := ih (w := emit w j) (xs := xs ++ j.2)
      (hs := hs ++ [packHead (n := n) (j.1,narrow _ (xs.length+j.2.length))]) ha hb
      (by rw [List.length_append,List.length_cons,List.length_nil]; omega)
      (by rw [List.length_append]; omega) (by omega)
    rw [List.foldl_cons]
    refine ⟨?_,?_,hv'.trans ?_⟩
    · simpa only [List.append_assoc,List.cons_append,List.nil_append,List.length_append,
        directory] using ha'
    · simpa only [List.append_assoc,contents] using hb'
    · rw [hv,high,zero_add,one_mul,max_assoc]

end DyadicRank.Sieve.Pinned.Discovery.Reservation
