import MathProofs.DyadicRank.StoredPoolGather
import MathProofs.DyadicRank.StoredProjectRows

/-! One bound on the shared work area suffices for every subpool.
The size uses the original length and volume, without a rank input. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Lookup (Packed)

def ceiling (out w a v : ℕ) := out + w*(3*v+3*a^2+4*a)

variable {N : Rows} {t : Shore} {xs ys : List ℕ} {tmp out w top : ℕ}

theorem volume_sub (hx : xs.Nodup) (hy : ys.Nodup) (hs : ys ⊆ xs) :
    volume N ys ≤ volume N xs := by
  unfold volume
  rw [← List.sum_toFinset _ hy,← List.sum_toFinset _ hx]
  exact Finset.sum_le_sum_of_subset (fun _ h => List.mem_toFinset.mpr (hs (List.mem_toFinset.mp h)))

theorem hits_le (N : Rows) (t : Shore) (xs : List ℕ) :
    (keys N t xs).length ≤ volume N xs :=
  (inspect_size N t xs.length xs 0).2.trans_eq (inspect_size ..).1

theorem peak_le (hx : xs.Nodup) (hy : ys.Nodup) (hs : ys ⊆ xs) (t : Shore) :
    Project.peak out (keys N t xs).length xs.length (Project.frame N t xs ys out w) ≤
      ceiling out w xs.length (volume N xs) := by
  have ha := hy.length_le_of_subset hs
  have hv := volume_sub (N := N) hx hy hs
  have hm := hits_le N t xs
  have hk := hits_le N t ys
  have h₁ := Nat.mul_le_mul ha ha
  have h₂ := Nat.mul_le_mul_left xs.length ha
  have he : (keys N t xs).length + total ys.length (keys N t ys).length +
      ys.length*xs.length ≤ 3*volume N xs+3*xs.length^2+4*xs.length := by
    rw [total,Nat.mul_succ,sq,Nat.mul_comm ys.length xs.length]
    omega
  simp only [Project.peak,Project.frame,Sort.high,Sort.endSort,layout,Project.line,
    Project.pos,limit,ceiling,max_le_iff,Nat.add_assoc,Nat.mul_assoc w,← Nat.mul_add w]
  exact ⟨Nat.add_le_add_left (Nat.mul_le_mul_left w (by omega)) _,
    ⟨Nat.add_le_add_left (Nat.mul_le_mul_left w (by omega)) _,
      Nat.add_le_add_left (Nat.mul_le_mul_left w (by omega)) _⟩,
    Nat.add_le_add_left (Nat.mul_le_mul_left w (by omega)) _⟩

structure Room (N : Rows) (t : Shore) (xs : List ℕ) (tmp out w top : ℕ) : Prop where
  file : tmp+w*(Emit.serial N xs).length ≤ out
  space : ceiling out w xs.length (volume N xs) ≤ top

theorem Room.restrict (h : Room N t xs tmp out w top)
    (hx : xs.Nodup) (hy : ys.Nodup) (hs : ys ⊆ xs) : Room N t ys tmp out w top := by
  have ha := hy.length_le_of_subset hs
  have hv := volume_sub (N := N) hx hy hs
  refine ⟨le_trans ?_ h.file,le_trans ?_ h.space⟩
  · rw [Emit.serial_length,Emit.serial_length]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add ha hv)) _
  · unfold ceiling
    have := Nat.pow_le_pow_left ha 2
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

theorem Room.high (h : Room N t xs tmp out w top) :
    Sort.high (layout N t xs out w) ≤ top := by
  have hm := hits_le N t xs
  refine le_trans ?_ h.space
  simp only [Sort.high,Sort.endSort,limit,layout,ceiling,max_le_iff,Nat.add_assoc,← Nat.mul_add w]
  rw [total,Nat.mul_succ,sq]
  exact ⟨Nat.add_le_add_left (Nat.mul_le_mul_left w (by omega)) _,
    Nat.add_le_add_left (Nat.mul_le_mul_left w (by omega)) _⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool
