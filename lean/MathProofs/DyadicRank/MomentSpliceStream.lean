import MathProofs.DyadicRank.MomentSpliceBits

/-! The columns of the two streams agree in shape. A word switch
costs one control read followed by eight operations per cell. -/
noncomputable section
namespace DyadicRank.MomentSplice
open Arena (Word)
open MomentWire (Cells stream word digits digits_size dump)
variable {b m : ℕ}

def image (f : Fin m → Word b) := stream (word b) (List.ofFn f)

theorem image_cons (f : Fin (m+1) → Word b) :
    image f = digits b (f 0) ++ image (fun i : Fin m => f i.succ) := by
  simp only [image,List.ofFn_succ,stream,word]

theorem weave_eq (c : Fin m → Bool) (x y : Fin m → Word b) (s t : Cells) :
    weave b (List.ofFn c) (image x ++ s) (image y ++ t) =
      (image (fun i => if c i then y i else x i) ++ s,m*(8*b+1)) := by
  induction m with
  | zero => simp [image,stream,weave]
  | succ m ih =>
    let d := fun i : Fin m => c i.succ
    let u := fun i : Fin m => x i.succ
    let v := fun i : Fin m => y i.succ
    have h := copy_eq (c 0) (weave b (List.ofFn d)) (digits b (x 0)) (digits b (y 0))
      (image u ++ s) (image v ++ t) ((digits_size _ _).trans (digits_size _ _).symm)
    rw [digits_size,ih] at h
    rw [List.ofFn_succ,weave,image_cons x,image_cons y,image_cons,List.append_assoc,
      List.append_assoc,List.append_assoc]
    simp only [d,u,v] at h
    simp only [h,Nat.succ_mul,← Nat.add_assoc]
    cases c 0 <;> simp

def atWord (a : Array (Word b)) (i : Fin m) := a[i.val]?.getD (Arena.narrow b 0)

theorem dump_eq (a : Array (Word b)) (ha : a.size = m) :
    dump (word b) a = image (fun i : Fin m => atWord a i) := by
  have he : a = Array.ofFn (fun i : Fin m => atWord a i) := by
    apply Array.ext
    · simpa only [Array.size_ofFn] using ha
    · intro i hi _
      simp only [Array.getElem_ofFn,atWord,Array.getElem?_eq_getElem hi,Option.getD_some]
  exact (congrArg (dump (word b)) he).trans (by simp only [dump,Array.toList_ofFn,image])

end DyadicRank.MomentSplice
