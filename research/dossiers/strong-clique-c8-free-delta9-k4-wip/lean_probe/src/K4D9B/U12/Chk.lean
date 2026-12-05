module

public import K4D9B.Step
public import K4D9B.SCD

/-!
K4D9B.U12.Chk — Bool checker for the 11 → 12 attachment step of `U_sc(12) ≤ 28` (route (a'), no DeltaLe trees; native,
Neon review pending). For a bank11 parent `P`, every sublist `Nb` of `0..10` with `|Nb| ≤ 5` and `ecnt 11 P + |Nb| ≥ 29`
is *closed*: it contains a hub `a ∈ H` (certified: `deg 12 (child 11 P [a]) a > 9`), or a pair `a, b` of `Wp` (certified:
an 8-cycle `c` of `child 11 P [a, b]`), or it is a residual attachment in `R` (whose SC-cut certificates are checked separately, `resOK`).
Closedness is monotone, so `go` enumerates the sublists depth-first and prunes at closed prefixes.
-/

@[expose] public section
namespace K4D9B.U12
open K4D10S.CS K4D9B K4D9B.St

/-- residual attachments `R` (lists `Nb`) each have an SC-cut certificate for their 12-vertex child -/
def resOK (P : Nat) (R : List (List Nat)) : Prop :=
  ∀ Nb ∈ R, ∃ Am Bm tA tB pA pB, scOK 12 (child 11 P Nb) Am Bm tA tB pA pB = true

/-- `compB` split by its first vertex, so that a large SC-cut comparison can be kernel-checked piecewise -/
def cbA (Am Bm : List Nat) (pA pB : List (List Nat)) (a1 : Nat) : Bool :=
  Am.all fun a2 => a1 == a2 || Bm.all fun b1 => Bm.all fun b2 => b1 == b2 ||
    pA.any fun p => p.head? == some a1 && p.getLast? == some a2 &&
      pB.any fun q => q.head? == some b2 && q.getLast? == some b1 && p.length + q.length == 8

theorem compB_eq (Am Bm : List Nat) (pA pB : List (List Nat)) : compB Am Bm pA pB = Am.all (cbA Am Bm pA pB) := rfl

/-- `scOK` without its `compB` conjunct -/
def scPre (N A : Nat) (Am Bm : List Nat) (tA tB : List (Nat × Nat × Nat)) (pA pB : List (List Nat)) : Bool :=
  Am.all (· < N) && Bm.all (· < N) && Am.all (fun a => !Bm.contains a) && tauB Am A tA && tauB Bm A tB &&
    pA.all (pinB Am A) && pB.all (pinB Bm A)

theorem scOK_of {N A : Nat} {Am Bm : List Nat} {tA tB : List (Nat × Nat × Nat)} {pA pB : List (List Nat)}
    (h1 : scPre N A Am Bm tA tB pA pB = true) (h2 : ∀ a ∈ Am, cbA Am Bm pA pB a = true) :
    scOK N A Am Bm tA tB pA pB = true := by
  show (scPre N A Am Bm tA tB pA pB && compB Am Bm pA pB) = true
  rw [compB_eq, h1, List.all_eq_true.2 h2]; rfl

def closed (H : List Nat) (Wp : List (Nat × Nat × List Nat)) (l : List Nat) : Bool :=
  l.any (fun x => H.contains x) || Wp.any (fun p => l.contains p.1 && l.contains p.2.1)

def leaf (E : Nat) (H : List Nat) (Wp : List (Nat × Nat × List Nat)) (R : List (List Nat)) (l : List Nat) : Bool :=
  decide (5 < l.length) || decide (E + l.length < 29) || closed H Wp l || R.contains l

def go (E : Nat) (H : List Nat) (Wp : List (Nat × Nat × List Nat)) (R : List (List Nat)) : List Nat → List Nat → Bool
  | pre, [] => leaf E H Wp R pre
  | pre, x :: l => go E H Wp R pre l &&
      (decide (5 < pre.length + 1) || closed H Wp (pre ++ [x]) || go E H Wp R (pre ++ [x]) l)

def chkP (P : Nat) (H : List Nat) (Wp : List (Nat × Nat × List Nat)) (R : List (List Nat)) : Bool :=
  (List.range 12).all (fun y => !has P 11 y && !has P y 11) &&
    H.all (fun a => decide (a < 11) && decide (9 < deg 12 (child 11 P [a]) a)) &&
    Wp.all (fun p => decide (p.1 < 11) && decide (p.2.1 < 11) && c8B 12 (child 11 P [p.1, p.2.1]) p.2.2) &&
    go (ecnt 11 P) H Wp R [] (List.range 11)

end K4D9B.U12
end
