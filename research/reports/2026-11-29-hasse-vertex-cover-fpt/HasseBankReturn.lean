import HasseBankFrame

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Routines Odometer CoMoMRecursiveEvaluator CoMoMContraction CoMoMActualStep
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

variable {M r w : ℕ} {s : Store Reg} {m : Fin M → ℕ} {P : Alphabet (r+1) → ℤ}
  {D : Fin M → Alphabet (r+1) → ℚ}

def bankHandlers (finish : Flow Reg) (cell : Bool) :=
  if cell then resumeBank finish else beginBank

def scalarStore (s : Store Reg) (m : Fin M → ℕ) (D : Fin M → Alphabet (r+1) → ℚ)
    (P : Alphabet (r+1) → ℤ) (w : ℕ) :=
  stored (down s w P) false w (Exec.point r (inactiveD D) m (subTarget P)).num

/-- The least family containing the supplied roots and closed under the
three descents. In particular a cell child carries the exact older blocks,
the scalar record, and the suffix of its own block. -/
inductive BankReach (seed : FrameInv (Fin M)) (w : ℕ) : FrameInv (Fin M)
  | root {d D m p s : _} : seed d D m p s → BankReach seed w d D m p s
  | zero {r D m P s : _} : BankReach seed w (r+1) D m P s → P (active (Alphabet r)) = 0 →
      BankReach seed w r (inactiveD D) m (subTarget P) (down s w P)
  | scalar {r D m P s : _} : BankReach seed w (r+1) D m P s → 0 < P (active (Alphabet r)) →
      BankReach seed w r (inactiveD D) m (subTarget P) (marked (tagged (down s w P) false))
  | cell {r D m P s : _} : BankReach seed w (r+1) D m P s → 0 < P (active (Alphabet r)) →
      ∀ j < (M+1)^r, deg (roundOffset M r j) ≤ M → ∀ k : Fin M,
      BankReach seed w r (inactiveD D) (VertexCoverMoments.bump m k) (shiftedP M (subTarget P) j)
        (cellFrame (blockFrame (scalarStore s m D P w) m (inactiveD D) (subTarget P) w j)
          m (inactiveD D) (shiftedP M (subTarget P) j) w k)

variable {seed : FrameInv (Fin M)}

theorem BankFrame.afterScalar (h : BankFrame w m P s) (D : Fin M → Alphabet (r+1) → ℚ) :
    BankFrame w m (subTarget P) (scalarStore s m D P w) :=
  (h.descend.scalar w _).2

theorem BankFrame.reserve (h : BankFrame w m P s) (i : Alphabet r) :
    -2^w + ((r:ℤ)+1)*M ≤ subTarget P i := by
  simpa [subTarget] using (h.margin (.inl i)).1

theorem BankReach.layout (root : ∀ d A l q v, seed d A l q v → BankFrame w l q v)
    {d A l q v} (h : BankReach seed w d A l q v) : BankFrame w l q v := by
  induction h with
  | root h => exact root _ _ _ _ _ h
  | zero _ _ ih => exact ih.descend
  | scalar _ _ ih => exact (ih.descend.scalar w 0).1
  | cell _ _ j _ ok k ih =>
    exact ((ih.afterScalar _).block ih.reserve _ j ok).cell _ k

def bankTime (M S w B r n : ℕ) :=
  traversalCost M r (callTime w M r (blockTime M S w B r)) n

/-- The solver continuation starts with the initial table already built.
No descent or child trace is required of this continuation. -/
theorem bankReturnLaw (pos : 0 < M) (finish : Flow Reg) (cost : ℕ → ℕ)
    (mono : Monotone cost)
    (root : ∀ d A l q v, seed d A l q v → BankFrame w l q v)
    (solve : ∀ r D m P s, BankReach seed w (r+1) D m P s → 0 < P (active (Alphabet r)) →
      ∃ n, descentCost w (cost r) r + 4*w+8 +
          bankTime M (List.ofFn m).sum w (cost r) r n ≤ cost (r+1) ∧
        ThenLoop (bankHandlers finish) finish
          (filled (scalarStore s m D P w) m (inactiveD D) (subTarget P) w ((M+1)^r))
          (answerWord (down s w P) w (Exec.point (r+1) D m P).num) n) :
    ReturnLaw (bankHandlers finish) w cost (BankReach seed w) := by
  refine ⟨mono,fun _ _ _ _ _ h => (h.layout root).call,
    fun _ _ _ _ _ h => (h.layout root).range,
    fun _ _ _ _ _ h hx => h.zero hx,fun _ _ _ _ _ h hx => h.scalar hx,?_⟩
  intro r ih D m P s reach hx
  obtain ⟨n,le,done⟩ := solve r D m P s reach hx
  have h := reach.layout root
  have f := h.afterScalar D
  let v := scalarStore s m D P w
  refine ⟨_,le,?_⟩
  apply buildBank v m (inactiveD D) (subTarget P) w (B := cost r) pos
    (next := bankHandlers finish) (finish := finish) rfl (v (work 5)) (v (work 21))
    (fun j _ => (f.fill _ j).sweep) (fun j _ => (f.fill _ j).clean) f.call.target _ done
  intro j hj ok
  have b := f.block h.reserve (inactiveD D) j ok
  exact ⟨b.normalize,b.call,b.range,fun k => ih _ _ _ _ (reach.cell hx j hj ok k)⟩

end HasseCounting.Stack.SampleSweep
