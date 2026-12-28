import MathProofs.HasseJump.CountingTape

/-! # The machine never measures either length of the supplied tape

The time law for getD charges a polynomial in the index. Both indices
come from the computed address table. Two list maps suffice to recover
the tagged rows, with cost independent of the Boolean input.
-/

namespace HasseJump.CountingPosition
open HasseTreedepth Param
open HasseJump.AnchorOrder (Batch)

private def localSize {A : Type} [Code A] (q : Tape × A) := csize q.2

private theorem local_sum {A : Type} [Code A] {v : Tape × A → ℕ}
    (p : PolyIn v localSize) :
    PolyIn (fun q : Tape × List A =>
      (q.2.map fun a => v (q.1,a)).sum + q.2.length + 1) localSize := by
  obtain ⟨c,e,h⟩ := p
  have len : PolyIn (fun q : Tape × List A => q.2.length) localSize :=
    PolyIn.self.mono fun q => length_le_csize q.2
  have each : PolyIn (fun q : Tape × List A => c * (localSize q + 1)^e) localSize :=
    ⟨c,e,fun _ => le_rfl⟩
  refine (((len.mul each).add len).add (PolyIn.const 1)).mono fun q => ?_
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply sum_map_le_of_mem
  intro a ha
  exact (h (q.1,a)).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.succ_le_succ (csize_le_of_mem ha)) _))

variable {M : CostModel}

theorem sample_time :
    ∃ t, M.Runs (fun z : Tape × ℕ × ℕ => sample z.1 z.2) t ∧ PolyIn t localSize := by
  obtain ⟨a,raw⟩ := M.fst (α := Tape) (β := ℕ × ℕ)
  obtain ⟨b,pair⟩ := M.snd (α := Tape) (β := ℕ × ℕ)
  obtain ⟨d,i⟩ := M.fst (α := ℕ) (β := ℕ)
  obtain ⟨f,j⟩ := M.snd (α := ℕ) (β := ℕ)
  obtain ⟨c,e,row⟩ := M.getD ([] : List Bool)
  obtain ⟨g,k,bit⟩ := M.getD false
  have outer := M.comp (M.pair raw (M.comp pair i)) row
  have run := M.comp (M.pair outer (M.comp pair j)) bit
  have left : PolyIn (fun z : Tape × ℕ × ℕ => c * (z.2.1+1)^e) localSize :=
    ⟨c,e,fun z => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.succ_le_succ ((Nat.le_succ _).trans (csize_fst_le z.2))) _)⟩
  have right : PolyIn (fun z : Tape × ℕ × ℕ => g * (z.2.2+1)^k) localSize :=
    ⟨g,k,fun z => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.succ_le_succ ((Nat.le_succ _).trans (csize_snd_le z.2))) _)⟩
  exact ⟨_,M.recode run (fun _ => rfl),
    (((PolyIn.const (a+(b+d))).add left).add (PolyIn.const (b+f))).add right⟩

theorem fillRow_time :
    ∃ t, M.Runs (fun z : Tape × AddressRow => fillRow z.1 z.2) t ∧ PolyIn t localSize := by
  obtain ⟨t,read,p⟩ := sample_time (M := M)
  obtain ⟨a,raw⟩ := M.fst (α := Tape) (β := AddressRow)
  obtain ⟨b,pair⟩ := M.snd (α := Tape) (β := AddressRow)
  obtain ⟨d,tag⟩ := M.fst (α := Batch.Tagged) (β := List (ℕ × ℕ))
  obtain ⟨f,points⟩ := M.snd (α := Batch.Tagged) (β := List (ℕ × ℕ))
  have sub : PolyIn (fun z : Tape × AddressRow => csize z.2.2) localSize :=
    PolyIn.self.mono fun z => csize_snd_le z.2
  have all := PolyIn.comp (f := fun z : Tape × AddressRow => (z.1,z.2.2)) (local_sum p) sub
  have scan := M.comp (M.pair raw (M.comp pair points)) (M.map read)
  exact ⟨_,M.pair (M.comp pair tag) scan,
    (PolyIn.const (b+d)).add ((PolyIn.const (a+(b+f))).add all)⟩

theorem fill_time :
    ∃ t, M.Runs (fun z : Tape × List Batch.Tagged => fill z.2 z.1) t ∧
      PolyIn t (fun z => csize z.2) := by
  obtain ⟨_,step,p⟩ := fillRow_time (M := M)
  obtain ⟨⟨_,prepare,cost⟩,size⟩ := pts_addresses (M := M)
  obtain ⟨a,raw⟩ := M.fst (α := Tape) (β := List Batch.Tagged)
  obtain ⟨b,qs⟩ := M.snd (α := Tape) (β := List Batch.Tagged)
  have input : PolyIn (fun z : Tape × List Batch.Tagged => csize z.2) localSize := PolyIn.self
  have prep := PolyIn.comp (f := Prod.snd) cost input
  have cap := PolyIn.comp (f := Prod.snd) size input
  have scan := PolyIn.comp (f := fun z : Tape × List Batch.Tagged => (z.1,addresses z.2))
    (local_sum p) cap
  have run := M.comp (M.pair raw (M.comp qs prepare)) (M.map step)
  exact ⟨_,run,((PolyIn.const a).add ((PolyIn.const b).add prep)).add scan⟩

end HasseJump.CountingPosition
