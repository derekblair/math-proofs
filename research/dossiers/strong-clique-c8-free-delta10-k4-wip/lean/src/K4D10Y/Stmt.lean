module

public import K4D10F.Frame

/-!
K4D10Y.Stmt — statement-level definitions for the Δ = 10 assembly (native, Neon review pending): `Cell` (the same body as
`K4D10F.OpenCell`) and `Big34_9`. Only `K4D10F.Frame` (definitions of inK, hD) is imported, so the assembly modules (which depend on
Stmt and on the thin interfaces K4D10Y.I.*) do not load the certificate trees (VERDICT6 E1).
-/

@[expose] public section
namespace K4D10Y
open SimpleGraph KGen K4D10F

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- the statement owed for cell (u, t) (definitionally `K4D10F.OpenCell`) -/
def Cell (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (u t : ℕ) : Prop :=
  ∀ U : Finset V, U.card = u → compHalfSum (edgeInducedGraph G C hC.1) U = t →
    (∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) →
    C.card + (inducedEdges G U).card ≤ u * 10 + hD t → C.card ≤ 49

/-- `Big34` restricted to a 9-vertex exterior component. -/
def Big34_9 (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) : Prop :=
  ∀ U : Finset V, U.card = 3 → compHalfSum (edgeInducedGraph G C hC.1) U = 4 →
    (∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17) →
    ∀ Q : Finset V, Q.card = 9 → (∀ q ∈ Q, q ∉ U) →
      (∀ e ∈ C, (∀ v ∈ e, v ∉ U) → ∀ v ∈ e, v ∈ Q) →
      20 + (inducedEdges G U).card ≤ (C.filter fun e => ∀ v ∈ e, v ∉ U).card → C.card ≤ 49

end K4D10Y
end
