import MathProofs.DyadicRank.MomentJointSumStream
import MathProofs.DyadicRank.MomentSpliceRead

/-! Start with the two heads one image apart. Only the first
prefix is replaced. Sample that prefix to obtain the returned
array, charging both positioning and the final readback. -/
noncomputable section
namespace DyadicRank.MomentJoint
open Arena (Word)
open MomentWire (Cells Result sample word load dump)
open MomentSplice (sample_take)
variable {m b : ℕ}

def readSum (m b : ℕ) (s t : Cells) : Result (b+1) :=
  let k := m*(b+1)
  let z := zipSum b m (s.take k ++ t) t
  let a := sample k z.1
  ⟨(load (word (b+1)) m a.1).1,z.1,2*k+z.2+a.2⟩

def readFee (m b : ℕ) := 2*(m*(b+1))+m*pairFee b+3*(m*(b+1))

theorem readFee_le (m b : ℕ) : readFee m b ≤ 20*(m*(b+1)) := by
  have he : readFee m b = m*(2*(b+1)+pairFee b+3*(b+1)) := by unfold readFee; ring
  rw [he,Nat.mul_left_comm 20 m]
  exact Nat.mul_le_mul_left _ (by unfold pairFee; omega)

theorem readSum_eq {x y : Array (Word (b+1))} {s t : Cells}
    (hx : x.size = m) (hy : y.size = m)
    (hs : sample (m*(b+1)) s = (dump (word (b+1)) x,3*(m*(b+1))))
    (ht : sample (m*(b+1)) t = (dump (word (b+1)) y,3*(m*(b+1)))) :
    readSum m b s t =
      ⟨sumImage m x y,dump (word (b+1)) (sumImage m x y) ++ t,readFee m b⟩ := by
  have hl : s.take (m*(b+1)) = dump (word (b+1)) x :=
    (sample_take _ _).symm.trans (congrArg Prod.fst hs)
  have hr : t.take (m*(b+1)) = dump (word (b+1)) y :=
    (sample_take _ _).symm.trans (congrArg Prod.fst ht)
  have he := zip_dump x y t (t.drop (m*(b+1))) hx hy
  have hd : dump (word (b+1)) y ++ t.drop (m*(b+1)) = t := by rw [← hr,List.take_append_drop]
  rw [hd] at he
  have hw : (dump (word (b+1)) (sumImage m x y)).length = m*(b+1) :=
    (MomentWire.dump_size _ _).trans (congrArg (· * (b+1)) (sum_size m x y))
  have ha := MomentWire.sample_image (dump (word (b+1)) (sumImage m x y)) t
  rw [hw] at ha
  have hu := MomentWire.load_dump (word (b+1)) (sumImage m x y) []
  rw [sum_size,List.append_nil] at hu
  simp only [readSum,hl,he,ha,hu,readFee]

end DyadicRank.MomentJoint
