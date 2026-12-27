import MathProofs.DyadicRank.PackedImages

/-! Build the two arrays together. The exclusive end after a row
is exactly the field that its successor needs. The peak includes
the stop, and stays zero when the input list is empty. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Packed
open Arena (Word narrow narrow_ok)
open Cache.Slots (transfer)
open Cache.Slots.Deferred (cursorWidth advance advance_spec)
variable {n L : ℕ}

structure Builder (n L : ℕ) where
  table : Table n
  count : Word (headWidth n)
  used : Word (dataWidth n)
  peak : Word L
  fee : ℕ

def jobRate (n L : ℕ) :=
  2*cursorWidth n+1+transfer (headWidth n) (headBits n)+headWidth n+1+2*(L+1)+1

def packCost (n L e u : ℕ) := 1+u*imageRate n L+e*jobRate n L

/-- Commit a completed row from either a list or a linked chain. -/
def finishRow (a : Builder n L) (key : Key n) (z : Row n L) : Builder n L :=
  let t := BufferStack.observe L a.peak.val z.need.val
  let i := advance (headWidth n) a.count.val 1
  let dir := a.table.headers.push (packHead (n := n) (key,z.pos))
  let bill := 2*cursorWidth n+1+transfer (headWidth n) (headBits n)+i.2+1+t.2+1
  ⟨⟨dir,z.data⟩,i.1,z.pos,narrow L t.1,a.fee+z.fee+bill⟩

def appendJob (fixed stride : ℕ) (a : Builder n L) (j : Job n) : Builder n L :=
  finishRow a j.1 (loadRow L fixed stride a.table.images a.used j.2)

/-- The maximum of an affine row size, including one stop per job.
The empty family reserves no space, even when the intercept is positive. -/
def high (fixed stride : ℕ) : List (Job n) → ℕ
  | [] => 0
  | j::js => max (fixed+stride*j.2.length+1) (high fixed stride js)

theorem appendJob_at (fixed stride : ℕ) (a : Builder n L) (j : Job n)
    (hh : a.count.val+1 < 2^headWidth n) (hd : a.used.val+j.2.length < 2^dataWidth n)
    (ht : fixed+stride*j.2.length+1 < 2^L) :
    let z := appendJob fixed stride a j
    z.table.headers.toList = a.table.headers.toList ++
      [packHead (n := n) (j.1,narrow (dataWidth n) (a.used.val+j.2.length))] ∧
    z.table.images.toList = a.table.images.toList ++ j.2 ∧
    z.count.val = a.count.val+1 ∧ z.used.val = a.used.val+j.2.length ∧
    z.peak.val = max a.peak.val (fixed+stride*j.2.length+1) ∧
    z.fee = a.fee+j.2.length*imageRate n L+jobRate n L := by
  obtain ⟨hi,he,hu,hs,hc⟩ := loadRow_at L fixed stride a.table.images a.used j hd ht
  have ha := advance_spec hh
  have hm : a.peak.val < 2^L := a.peak.isLt
  have ho := BufferStack.observe_spec hm ht
  refine ⟨?_,hi,ha.2,hu,?_,?_⟩
  · simp [appendJob,finishRow,he]
  · simp only [appendJob,finishRow,hs,ho]
    exact narrow_ok _ _ (by omega)
  · simp only [appendJob,finishRow,hs,ho,hc,ha.1,jobRate]

def write (fixed stride : ℕ) : List (Job n) → Builder n L → Builder n L
  | [], a => {a with fee := a.fee+1}
  | j::js, a => write fixed stride js (appendJob fixed stride a j)

set_option maxHeartbeats 800000 in
theorem write_at (fixed stride : ℕ) (js : List (Job n)) (a : Builder n L)
    (hh : a.count.val+js.length < 2^headWidth n)
    (hd : a.used.val+(contents js).length < 2^dataWidth n)
    (ht : high fixed stride js < 2^L) :
    let z := write fixed stride js a
    z.table.headers.toList = a.table.headers.toList ++ directory a.used.val js ∧
    z.table.images.toList = a.table.images.toList ++ contents js ∧
    z.count.val = a.count.val+js.length ∧ z.used.val = a.used.val+(contents js).length ∧
    z.peak.val = max a.peak.val (high fixed stride js) ∧
    z.fee = a.fee+packCost n L js.length (contents js).length := by
  induction js generalizing a with
  | nil => simp [write,directory,contents,high,packCost]
  | cons j js ih =>
    rw [List.length_cons] at hh
    rw [contents,List.length_append] at hd
    have hrt : high fixed stride (j::js) =
        max (fixed+stride*j.2.length+1) (high fixed stride js) := rfl
    rw [hrt] at ht
    let t := appendJob fixed stride a j
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := appendJob_at fixed stride a j
      (by omega) (by omega) (by omega)
    have hcount : t.count.val = a.count.val+1 := h₃
    have hused : t.used.val = a.used.val+j.2.length := h₄
    obtain ⟨u,v,r,s,m,c⟩ := ih t (by rw [hcount]; omega) (by rw [hused]; omega) (by omega)
    rw [write]
    refine ⟨u.trans ?_,v.trans ?_,r.trans ?_,s.trans ?_,m.trans ?_,c.trans ?_⟩
    · simp only [t,h₁,h₄,directory,List.append_assoc,List.cons_append,List.nil_append]
    · rw [contents,← List.append_assoc]
      exact congrArg (· ++ contents js) h₂
    · rw [hcount,List.length_cons]
      omega
    · rw [hused,contents,List.length_append,Nat.add_assoc]
    · rw [hrt,← max_assoc]
      exact congrArg (fun d => max d (high fixed stride js)) h₅
    · rw [show t.fee = _ from h₆,List.length_cons,contents,List.length_append]
      unfold packCost
      rw [Nat.add_mul,Nat.succ_mul js.length (jobRate n L)]
      omega

end DyadicRank.Sieve.Pinned.Discovery.Packed
