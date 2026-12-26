import HasseSampleRound

namespace HasseCounting.Stack.SampleSweep
local notation:max v "[" k " ↦ " t "]" => Function.update v k t
open HasseVertexCoverFPT CoMoMGenericMinors Arith

noncomputable def context (I : Input) (j : ℕ) : Context :=
  ⟨(Exec.core I).length,I.n,Loop.roundCensus I j⟩

noncomputable def numerator (I : Input) (j t : ℕ) :=
  (Exec.point (types (Points.order I j).length)
    (perturb (Points.roundD I j) (Points.roundB I j) t) (fun _ => 1) (Points.roundP I j)).num

noncomputable def width (I : Input) := Reader.pairWidth (Exec.core I).length I.n
noncomputable def limit (I : Input) := Layout.points (Exec.core I).length I.n

noncomputable def roundCost (I : Input) (B : ℕ) :=
  Reader.readerCost (limit I) + cost (width I - 1) (limit I) B

/-- The reader and sweep depend only on the kernel contract. This
also lets an independent evaluator specify the very same records. -/
theorem round_with (I : Input) (j B : ℕ) (p : Flow Reg) (num : ℕ → ℤ)
    (H : Kernel p (context I j) (width I) (Reader.retained I).length
      (Reader.retained I) num B) :
    RunsLE (fromMask p) (masked (context I j) (width I) (limit I)
      (Reader.gridBit (Points.order I j) (Fintype.card (Vertex I))))
      (output (context I j) (width I) (Reader.retained I) num) (roundCost I B) := by
  have hw : width I - 1 + 1 = width I := by
    have h : Points.interpWidth I.n ≤ width I := Reader.width_output _ _
    unfold Points.interpWidth at h
    omega
  have eq : Reader.kept (Reader.gridBit (Points.order I j) (Fintype.card (Vertex I)))
      (limit I) = Reader.retained I := by
    have h := Reader.retained_round I j
    rw [show (Points.order I j).length = (Exec.core I).length from Points.pick_length I j] at h
    unfold limit
    simpa only [vertex_card] using h
  have r := fromMask_runs (p := p) (u := context I j) (w := width I - 1)
    (G := limit I) (num := num) (B := B)
    (Reader.gridBit (Points.order I j) (Fintype.card (Vertex I)))
  rw [hw,eq] at r
  exact r H

theorem round_runs (I : Input) (j B : ℕ) (p : Flow Reg)
    (H : Kernel p (context I j) (width I) (Reader.retained I).length
      (Reader.retained I) (numerator I j) B) :
    RunsLE (fromMask p) (masked (context I j) (width I) (limit I)
      (Reader.gridBit (Points.order I j) (Fintype.card (Vertex I))))
      ((bank (context I j) (width I) (Reader.retained I).length List.nil
        (Lagrange.lagRecords (width I) (Reader.sample I)
          (fun i => (Reader.value I j i).num) (Reader.retained I).length).flatten)
          [Reg.den ↦ enc (width I) 1]) (roundCost I B) :=
  round_with I j B p (numerator I j) H

theorem bound (w G B : ℕ) :
    Reader.readerCost G + cost w G B ≤ 128*(G+1)^2*(w+1) + G*B := by
  unfold Reader.readerCost cost overhead
  ring_nf
  omega

theorem limit_bound (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) :
    limit I + 1 ≤ Reader.countFactor k * (I.n + 1) := by
  have hh : (Exec.core I).length ≤ 2*k := by
    rw [(Exec.core_perm I).length_eq, Finset.length_toList]
    exact chosen_le hk
  have he : Points.pointsExp (Exec.core I).length ≤ 2^4*(2*k+1)^2 := by
    unfold Points.pointsExp types
    nlinarith
  exact (Points.points_two_pow _ _).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) he))

def factor (b : ℕ → ℕ) (k : ℕ) :=
  128 * Reader.countFactor k ^ 2 * (8 * Reader.scale (2*k)^3) + Reader.countFactor k * b k

theorem factor_primitive {b : ℕ → ℕ} (hb : Nat.Primrec b) : Nat.Primrec (factor b) :=
  plus (HasseCounting.times (HasseCounting.times (Nat.Primrec.const 128)
    (power Reader.countFactor_primitive (Nat.Primrec.const 2))) Reader.width_primitive)
    (HasseCounting.times Reader.countFactor_primitive hb)

theorem round_bound (I : Input) {k : ℕ} (hk : hasCoverAtMost I k)
    (b : ℕ → ℕ) (d B : ℕ) (hb : B ≤ b k * (I.n+1)^d) :
    roundCost I B ≤ factor b k * (I.n+1)^max 5 (d+1) := by
  let N := I.n+1
  let C := Reader.countFactor k
  let W := 8 * Reader.scale (2*k)^3
  have hw : width I - 1 + 1 ≤ W*N^3 := by
    have h : Points.interpWidth I.n ≤ width I := Reader.width_output _ _
    unfold Points.interpWidth at h
    have h' : width I ≤ W*N^3 := Reader.width_labels I hk
    omega
  have hg : limit I + 1 ≤ C*N := limit_bound I hk
  have hg' : limit I ≤ C*N := by omega
  have hl : 1 ≤ N := Nat.succ_pos _
  refine (bound _ _ _).trans ?_
  calc
    _ ≤ 128*(C*N)^2*(W*N^3) + C*N*(b k*N^d) := by gcongr
    _ = 128*C^2*W*N^5 + C*b k*N^(d+1) := by ring
    _ ≤ (128*C^2*W + C*b k)*N^max 5 (d+1) := by
      rw [add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl (le_max_left _ _)))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl (le_max_right _ _)))

end HasseCounting.Stack.SampleSweep
