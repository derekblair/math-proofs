import MathProofs.DyadicRank.MomentSpliceStream
import MathProofs.DyadicRank.MomentWireOutput

/-! Read back the overwritten prefix only. The data fields of
the two earlier results are used in the specification alone. -/
noncomputable section
namespace DyadicRank.MomentSplice
open MomentWire (Cells Result sample word load dump)
open Arena (Word)
variable {m b : ℕ}

theorem sample_take (j : ℕ) (s : Cells) : (sample j s).1 = s.take j := by
  induction j generalizing s with
  | zero => simp [sample]
  | succ j ih => cases s <;> simp [sample,ih]

def join (c : Fin m → Bool) (x y : Array (Word b)) : Array (Word b) :=
  Array.ofFn fun i => if c i then atWord y i else atWord x i

theorem join_size (c : Fin m → Bool) (x y : Array (Word b)) :
    (join c x y).size = m := by simp [join]

theorem weave_dump (c : Fin m → Bool) (x y : Array (Word b)) (s t : Cells)
    (hx : x.size = m) (hy : y.size = m) :
    weave b (List.ofFn c) (dump (word b) x ++ s) (dump (word b) y ++ t) =
      (dump (word b) (join c x y) ++ s,m*(8*b+1)) := by
  rw [dump_eq x hx,dump_eq y hy,weave_eq]
  simp only [image,dump,join,Array.toList_ofFn]

def read (b : ℕ) (c : Fin m → Bool) (s t : Cells) : Result b :=
  let z := weave b (List.ofFn c) (s.take (m*b) ++ t) t
  let a := sample (m*b) z.1
  ⟨(load (word b) m a.1).1,z.1,2*(m*b)+z.2+a.2⟩

theorem read_eq (c : Fin m → Bool) {x y : Array (Word b)} {s t : Cells}
    (hx : x.size = m) (hy : y.size = m)
    (hs : sample (m*b) s = (dump (word b) x,3*(m*b)))
    (ht : sample (m*b) t = (dump (word b) y,3*(m*b))) :
    read b c s t =
      ⟨join c x y,dump (word b) (join c x y) ++ t,13*(m*b)+m⟩ := by
  have hl : s.take (m*b) = dump (word b) x := (sample_take _ _).symm.trans (congrArg Prod.fst hs)
  have hr : t.take (m*b) = dump (word b) y := (sample_take _ _).symm.trans (congrArg Prod.fst ht)
  have he := weave_dump c x y t (t.drop (m*b)) hx hy
  have hd : dump (word b) y ++ t.drop (m*b) = t := by rw [← hr,List.take_append_drop]
  rw [hd] at he
  have hw : (dump (word b) (join c x y)).length = m*b :=
    (MomentWire.dump_size _ _).trans (congrArg (· * b) (join_size c x y))
  have ha := MomentWire.sample_image (dump (word b) (join c x y)) t
  rw [hw] at ha
  have hu := MomentWire.load_dump (word b) (join c x y) []
  rw [join_size,List.append_nil] at hu
  simp only [read,hl,he,ha,hu]
  congr 1
  ring

end DyadicRank.MomentSplice
