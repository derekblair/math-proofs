import MathProofs.HasseJump.CountingWordTable

/-! # The flat reduction to digits of optimal extension counts

Regenerate the layout in the decoder. An occurrence of a target
question carries only a promised instance and a position.
-/

namespace HasseJump.WeightedCNF.WordTable
open HasseTreedepth Param CountingPosition CountingPosition.Flat

variable {M : CostModel} {B : Parameterized} {A : Type} [Code A]

private theorem lift {t : B.I → ℕ} (h : FPTBound B t) :
    FPTBound (withList B (List Bool)) (fun z => t z.1) := by
  obtain ⟨g,d,b⟩ := h
  exact ⟨g,d,fun z => b z.1⟩

/-- Pay for a second construction of the questions when decoding. -/
theorem recover {Y : Type} [Code Y] {data : B.I → A}
    {decodeRows : List Bool × A → Y}
    (step : ∃ s, M.Runs decodeRows s ∧ PolyIn s (fun z => csize z.2))
    (make : FPTComputable M B data) (size : FPTBound B (fun x => csize (data x)))
    {read : B.I × Y → List ℕ} {u : B.I × Y → ℕ}
    (finish : M.Runs read u)
    (hu : FPTBound (withList B Y) (fun z => u z + csize (read z))) :
    ∃ v, M.Runs (fun z : B.I × List Bool =>
      read (z.1,decodeRows (z.2,data z.1))) v ∧
      FPTBound (withList B (List Bool)) (fun z =>
        v z + csize (read (z.1,decodeRows (z.2,data z.1)))) := by
  obtain ⟨_,ask,ht⟩ := make
  obtain ⟨_,sampleRows,p⟩ := step
  obtain ⟨a,first⟩ := M.fst (α := B.I) (β := List Bool)
  obtain ⟨b,last⟩ := M.snd (α := B.I) (β := List Bool)
  let D := withList B (List Bool)
  let pair := fun z : B.I × List Bool => (z.1,decodeRows (z.2,data z.1))
  obtain ⟨f,d,bd⟩ := hu
  have extra : FPTBound D (fun z => u (pair z) + csize (read (pair z))) :=
    ⟨f,d,fun z => bd (pair z)⟩
  have sampling := CountingPosition.charge (B := D) (fun z => (z.2,data z.1)) p (lift size)
  have prep := sum_time (fixed D a)
    (sum_time (sum_time (fixed D b) (sum_time (fixed D a) (lift ht))) sampling)
  obtain ⟨g,e,lim⟩ := sum_time prep extra
  have stage := M.pair first (M.comp (M.pair last (M.comp first ask)) sampleRows)
  refine ⟨_,M.comp stage finish,g,e,fun z => le_trans ?_ (lim z)⟩
  exact (Nat.add_assoc _ _ _).le

end HasseJump.WeightedCNF.WordTable

namespace HasseJump.WeightedCNF.JumpReduction
open HasseTreedepth Param CountingPosition CountingPosition.Flat

variable {M : CostModel} {P : Problem} (r : JumpReduction M P)

def positions (x : P.base.I) := questions (r.bitRows x)

theorem positions_length (x : P.base.I) : (r.positions x).length ≤ csize (r.ask x) := by
  rw [positions,question_length]
  exact calls_le (r.ask x)

theorem positions_size (x : P.base.I) :
    csize (r.positions x) ≤ csize (r.ask x) * (2*csize (r.ask x)+5) :=
  (questions_size (r.bitRows x)).trans (questions_le (r.ask x))

theorem positions_param (x : P.base.I) (q : target.I) (hq : q ∈ r.positions x) :
    target.param q ≤ 2*((r.bound (P.base.param x))^2+1) := by
  obtain ⟨line,hline,hq⟩ := List.mem_flatten.mp hq
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hline
  exact r.bit_deletions x z hz q hq

theorem flat_table (cost : r.TapeCost) : WordTable M P target r.positions := by
  obtain ⟨read,t,u,correct,prepare,finish,f,d,bd⟩ := cost
  have ht : FPTBound P.base t := by
    refine ⟨f,d,fun x => ?_⟩
    have := bd x []
    omega
  have hu : FPTBound (withList P.base Tape) (fun z => u z + csize (read z)) := by
    refine ⟨f,d,fun z => ?_⟩
    obtain ⟨x,y⟩ := z
    have := bd x y
    change u (x,y) + csize (read (x,y)) ≤ f (P.base.param x) * (P.base.size x+1)^d
    omega
  have make : FPTComputable M P.base r.bitRows := ⟨t,prepare,ht⟩
  have shape : PTS M lengths := PTS.map' PTS.snd.length'
  obtain ⟨v,decode,hv⟩ := WordTable.recover (restore_time shape) make r.bit_size finish hu
  obtain ⟨_,project,p⟩ := (questions_time (M := M)).1
  have time := CountingPosition.charge (B := P.base) r.bitRows p r.bit_size
  obtain ⟨g,e,sz⟩ := r.bit_size
  have small (x : P.base.I) := (questions_size (r.bitRows x)).trans (sz x)
  have compiled := M.comp prepare project
  refine ⟨⟨_,compiled,sum_time ht time⟩,
    ⟨g,e,small⟩,⟨fun k => 2*((r.bound k)^2+1),r.positions_param⟩,
    ⟨g,e,fun x q hq => (target_size q).trans ((csize_le_of_mem hq).trans (small x))⟩,
    _,v,?_,decode,hv⟩
  intro x
  change read (x,restore (lengths (r.bitRows x)) ((questions (r.bitRows x)).map target.answer)) = _
  rw [genuine]
  exact correct x

end HasseJump.WeightedCNF.JumpReduction
