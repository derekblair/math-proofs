module

public import K4D10Y.Stmt
import K4D10Z.Bridge
import K4D10Z.Roots

/-!
K4D10Z.Big9 — `Big34_9` holds for every C₈-free graph of maximum degree ≤ 10 (native, Neon review pending).
`K4D10Z.Br.big34_9_of` (Mathlib bridge: normalisation, QH counting, survivor hub argument) applied to `K4D10Z.res_root`
(kernel-checked certificate: 120 root patterns, 395 modules under K4D10Z.P, checker `K4D10Z.chk` with `chk_sound`).
Bridge and certificate are imported privately, so importers load only K4D10Y.Stmt's closure.
-/

public section
namespace K4D10Z
open SimpleGraph KGen

theorem big34_9_holds {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) :
    K4D10Y.Big34_9 G C hC :=
  K4D10Z.Br.big34_9_of G hC8 C hC hdeg (fun d0 k1 k2 h1 h8 hk1 hk2 g hH => res_root d0 k1 k2 h1 h8 hk1 hk2 g hH)

end K4D10Z
end
