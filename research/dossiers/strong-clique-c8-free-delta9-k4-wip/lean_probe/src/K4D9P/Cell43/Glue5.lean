module

public import K4D9P.Cell43.BadQ
public import K4D9P.Q5
public import K4D9P.Full5

/-!
K4D9P.Cell43.Glue5 — the 5-vertex Q case of the (4,3) link at Δ = 9 (phase B1; native, Neon review pending):
`close5_of`: e(Q) = 10 on 5 labels forces K₅, closed by its job.
-/

@[expose] public section
namespace K4D9P
open SimpleGraph K4D9C K4D9P.Cell43

universe u

theorem close5_of (hK5 : BadQ.{u} 5 (cq5Of 1023) 10)
    {V : Type u} [Fintype V] [DecidableEq V] {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj]
    {uu e : Nat → V} {cq : List (Nat × Nat)} (r : Nat) (hr : r < 11)
    (H : HypJ G C uu e 5 cq (REPS.getD r []) (37 + (REPS.getD r []).length - 10)) (hE : popc 10 (qm5Of C e) = 10) :
    False := by
  have h := full5 _ qm5Of_lt hE
  have H' := H.to5
  rw [h] at H'
  exact hK5 V G C uu e r hr H'

end K4D9P
end
