import MathProofs.HasseJump.CountingBinary

/-! # Charging the full binary transcript of a nonadaptive counting reduction

The original reader is charged only on genuine replies. Its input may
contain large natural leaves after the polynomial-time decoding pass.
-/

namespace HasseJump.WeightedCNF.JumpReduction
open HasseTreedepth Param
open HasseJump.AnchorOrder (Batch)

variable {M : CostModel} {P : Problem} (r : JumpReduction M P)

def readBits (z : P.base.I × Batch.Mail) := r.read (z.1,z.2.map Batch.unbox)

theorem readBits_eq (x : P.base.I) :
    r.readBits (x,(r.ask x).map Batch.bits) = P.value x := by
  unfold readBits
  rw [Batch.list_encoding,r.correct]

private theorem charge {B : Parameterized} {A : Type} [Code A] {qs : B.I → A}
    {t : A → ℕ} (size : FPTBound B fun x => csize (qs x)) (cost : PolyIn t csize) :
    FPTBound B fun x => t (qs x) := by
  obtain ⟨f,d,h⟩ := size
  obtain ⟨c,e,g⟩ := cost
  exact ⟨fun k => Param.sup (fun _ => c) 0 * (f k+1)^e,d*e,fun x =>
    (g _).trans (query_bound (fun _ => c) e (le_refl 0) (h x))⟩

theorem binary_size :
    FPTBound P.base fun x => csize ((r.ask x).map Batch.bits) :=
  charge (B := P.base) (qs := r.ask) (t := fun qs => csize (qs.map Batch.bits))
    r.question_size Batch.bits_size

def BinaryCost : Prop :=
  ∃ t u, M.Runs r.ask t ∧ M.Runs r.readBits u ∧
    FPTBound P.base fun x => t x + u (x,(r.ask x).map Batch.bits) +
      csize (r.ask x) + csize ((r.ask x).map Batch.bits)

/-- One run to ask and one to recover, including both projections, all
digit arithmetic, all list cells and every duplicated tagged question. -/
theorem binary_cost : r.BinaryCost := by
  obtain ⟨t,u,ask,read,cost⟩ := r.cost
  obtain ⟨a,first⟩ := M.fst (α := P.base.I) (β := Batch.Mail)
  obtain ⟨b,second⟩ := M.snd (α := P.base.I) (β := Batch.Mail)
  obtain ⟨v,decode,pv⟩ := Batch.unbox_time (M := M)
  have copy : FPTBound P.base (fun _ => a+b) := ⟨fun _ => a+b,0,fun _ => by simp⟩
  have pass := charge (B := P.base) (qs := fun x => (r.ask x).map Batch.bits) r.binary_size pv
  obtain ⟨f,d,lim⟩ := sum_time (sum_time (sum_time cost copy) pass) r.binary_size
  have execute := M.comp (M.pair first (M.comp second decode)) read
  refine ⟨_,_,ask,execute,f,d,fun x => ?_⟩
  apply le_trans _ (lim x)
  apply le_of_eq
  change t x + (a + (b + v ((r.ask x).map Batch.bits)) +
    u (x,((r.ask x).map Batch.bits).map Batch.unbox)) + csize (r.ask x) +
    csize ((r.ask x).map Batch.bits) = _
  rw [Batch.list_encoding]
  ac_rfl

end HasseJump.WeightedCNF.JumpReduction
