import MathProofs.DyadicRank.PackedLayout

/-! Append the images in discovery order. In parallel add the slope
of the arity template to the space needed by the current job. The
two adders have different widths. No scan is needed to find a length. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Packed
open Arena (Word narrow narrow_ok)
open Cache.Slots (transfer)
open Cache.Slots.Deferred (cursorWidth advance advance_spec)
open Template (program slope build_size)
variable {n p L : ℕ}

structure Row (n L : ℕ) where
  data : Array (Fin n)
  pos : Word (dataWidth n)
  need : Word L
  fee : ℕ

def imageRate (n L : ℕ) :=
  let g := cursorWidth n
  g+1+transfer (dataWidth n) g+dataWidth n+L+1

def appendImage (stride : ℕ) (a : Row n L) (x : Fin n) : Row n L :=
  let g := cursorWidth n
  let d := advance (dataWidth n) a.pos.val 1
  let r := advance L a.need.val stride
  ⟨a.data.push x,d.1,r.1,a.fee+(g+1+transfer (dataWidth n) g+d.2+r.2+1)⟩

def appendImages (stride : ℕ) : List (Fin n) → Row n L → Row n L
  | [], a => a
  | x::xs, a => appendImages stride xs (appendImage stride a x)

theorem appendImages_spec (stride : ℕ) (xs : List (Fin n)) (a : Row n L)
    (hd : a.pos.val+xs.length < 2^dataWidth n)
    (hr : a.need.val+stride*xs.length < 2^L) :
    let z := appendImages stride xs a
    z.data.toList = a.data.toList ++ xs ∧ z.pos.val = a.pos.val+xs.length ∧
    z.need.val = a.need.val+stride*xs.length ∧ z.fee = a.fee+xs.length*imageRate n L := by
  induction xs generalizing a with
  | nil => simp [appendImages]
  | cons x xs ih =>
    rw [List.length_cons] at hd
    rw [List.length_cons,Nat.mul_succ] at hr
    let t := appendImage stride a x
    have hj := advance_spec (L := dataWidth n) (x := a.pos.val) (y := 1) (by omega)
    have ht := advance_spec (L := L) (x := a.need.val) (y := stride) (by omega)
    have hp : t.pos.val = a.pos.val+1 := hj.2
    have hs : t.need.val = a.need.val+stride := ht.2
    have hc : t.fee = a.fee+imageRate n L := by
      simp only [t,appendImage,imageRate,hj.1,ht.1]
    obtain ⟨hu,hv,hw,hf⟩ := ih t (by rw [hp]; omega) (by rw [hs]; omega)
    rw [appendImages]
    refine ⟨hu.trans ?_,hv.trans ?_,hw.trans ?_,hf.trans ?_⟩
    · simp [t,appendImage]
    · rw [hp,List.length_cons]
      omega
    · rw [hs,List.length_cons,Nat.mul_succ]
      omega
    · rw [hc,List.length_cons,Nat.succ_mul xs.length (imageRate n L)]
      omega

def loadRow (L fixed stride : ℕ) (data : Array (Fin n)) (pos : Word (dataWidth n))
    (xs : List (Fin n)) : Row n L :=
  appendImages stride xs ⟨data,pos,narrow L (fixed+1),0⟩

theorem loadRow_at (L fixed stride : ℕ) (data : Array (Fin n)) (pos : Word (dataWidth n))
    (j : Job n) (hd : pos.val+j.2.length < 2^dataWidth n)
    (ht : fixed+stride*j.2.length+1 < 2^L) :
    let z := loadRow L fixed stride data pos j.2
    z.data.toList = data.toList ++ j.2 ∧ z.pos = narrow (dataWidth n) (pos.val+j.2.length) ∧
    z.pos.val = pos.val+j.2.length ∧ z.need.val = fixed+stride*j.2.length+1 ∧
    z.fee = j.2.length*imageRate n L := by
  let a : Row n L := ⟨data,pos,narrow L (fixed+1),0⟩
  have ha : a.need.val = fixed+1 := narrow_ok _ _ (by omega)
  have hv : a.need.val+stride*j.2.length = fixed+stride*j.2.length+1 := by omega
  obtain ⟨hu,hp,hs,hc⟩ := appendImages_spec stride j.2 a hd (hv.trans_lt ht)
  exact ⟨hu,Fin.ext (hp.trans (narrow_ok _ _ hd).symm),hp,hs.trans hv,hc.trans (Nat.zero_add _)⟩

theorem loadRow_spec (L p : ℕ) (data : Array (Fin n)) (pos : Word (dataWidth n))
    (j : Job n) (hd : pos.val+j.2.length < 2^dataWidth n)
    (ht : (build p j).size+1 < 2^L) :
    let z := loadRow L (program p).length (slope (program p)) data pos j.2
    z.data.toList = data.toList ++ j.2 ∧ z.pos = narrow (dataWidth n) (pos.val+j.2.length) ∧
    z.pos.val = pos.val+j.2.length ∧ z.need.val = (build p j).size+1 ∧
    z.fee = j.2.length*imageRate n L := by
  rw [build_size] at ht ⊢
  exact loadRow_at L _ _ data pos j hd ht

end DyadicRank.Sieve.Pinned.Discovery.Packed
