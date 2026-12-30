import MathProofs.DyadicRank.StoredPacketsLength

/-! Write the entire packet stream and recover it from the first
bit. The row count supplies no boundary information to the reader.
An empty candidate order skips both passes. -/
noncomputable section
namespace DyadicRank.StoredPackets
open Batch (bits)
open StoredHead (write write_spec stamp slots)
open StoredPivot (active)
open MomentStream (inputCost)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I : Type} [LinearOrder I] [Fintype I] {n H : ℕ} {d : Bank} {f : I → Fin n}

def unitCost (H n : ℕ) := 3*stamp H n + ((1+probe H n) + 2*inputCost H (bits n))

theorem bound (H n J r : ℕ) (hi : 0 < r) :
    let a := (J+1)*r
    3*a*stamp H n + (J*r + (J*allowance H n r + inputCost H (bits n))) ≤
      a * unitCost H n := by
  intro a
  have hv : J*r ≤ a := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hw : J+1 ≤ a := Nat.le_mul_of_pos_right _ hi
  have hp := Nat.mul_le_mul_right (probe H n) hv
  have ht := Nat.mul_le_mul_right (inputCost H (bits n)) (show 2*J+1 ≤ a*2 by omega)
  unfold unitCost allowance
  rw [Nat.add_mul] at ht
  nlinarith only [hp,ht,hv]

def wire (H : ℕ) (f : I → Fin n) (as : List (Fin n × Finset I)) (d : Bank) :
    List (Fin n × Finset I) × Bank × ℕ :=
  if Fintype.card I = 0 then ([],d,0)
  else
    let z := write (packed f as) (addr H 0) d
    let a := read f z.1 (n+1) (addr H 0)
    (a.1,z.1,z.2.2+(as.length*Fintype.card I+a.2))

theorem wire_spec (hf : Function.Injective f) (R : I → Finset (Fin n))
    (hd : 0+(packed f (packets R)).length*bits n ≤ d.size)
    (ha : 0+(packed f (packets R)).length*bits n < 2^H) :
    let z := wire H f (packets R) d
    z.1 = packets R ∧ Window 0 (0+(packed f (packets R)).length*bits n) d z.2.1 ∧
      z.2.2 ≤ slots R * unitCost H n := by
  have hl : (packets R).length = (active R).card := by
    rw [packets,List.length_map,Finset.length_sort]
  by_cases h : Fintype.card I = 0
  · have he : active R = ∅ := by
      ext j
      simp only [active,Finset.mem_biUnion,Finset.notMem_empty,iff_false]
      rintro ⟨i,_,_⟩
      exact (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨i⟩)) h
    have hp := List.eq_nil_of_length_eq_zero (hl.trans (by rw [he,Finset.card_empty]))
    simp only [wire,h,ite_true]
    exact ⟨hp.symm,Window.refl _ _ _,Nat.zero_le _⟩
  · have hi := Nat.pos_of_ne_zero h
    obtain ⟨hw,hr,_,hc⟩ := write_spec _ hd ha
    have hs : (packets R).length ≤ n := hl.trans_le
      ((Finset.card_le_univ _).trans (Fintype.card_fin n).le)
    obtain ⟨he,ht⟩ := read_spec hf (packets R) n hs hr
    simp only [wire,h,ite_false,hc]
    refine ⟨he,hw,(Nat.add_le_add (Nat.mul_le_mul_right _ (words_slots f R hi))
      (Nat.add_le_add_left ht _)).trans ?_⟩
    rw [hl]
    exact bound H n _ _ hi

end DyadicRank.StoredPackets
