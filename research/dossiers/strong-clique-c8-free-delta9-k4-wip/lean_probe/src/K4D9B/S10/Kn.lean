module

public import K4D9B.Cnt
public import K4D9B.SCB
public import K4D9B.BankD

/-! K4D9B.S10.Kn — `nsc`: an SC-cut certificate for the label pattern `M` excludes a labelled copy of `M` (native, Neon review pending). -/

@[expose] public section
namespace K4D9B.S10.K
open SimpleGraph KGen K4D10F K4D10S.CS K4D10M K4D9B K4D9B.L

variable {V : Type*} [Fintype V] [DecidableEq V]
set_option linter.unusedSectionVars false

theorem nsc {G H : SimpleGraph V} (hsc : SC G H) (hfree : ¬ cycleGraph 8 ⊑ G) {Q : Finset V} {e : ℕ → V}
    {T M : ℕ} (hL : Lab 10 H Q e T) {Am Bm : List Nat} {tA tB : List (Nat × Nat × Nat)} {pA pB : List (List Nat)}
    (h : scOK 10 M Am Bm tA tB pA pB = true) (hM : T = M) : False := by
  subst hM
  obtain ⟨-, hinj, -, hadj⟩ := hL
  exact hfree (scOK_sound hsc hinj (fun x hx y hy hxy => (hadj x hx y hy).2 hxy) h)

end K4D9B.S10.K
end
