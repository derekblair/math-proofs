import MathProofs.Erdos151.RamseyBranch

/-! The largest tree is divided at its initial common-mark demands.
An individual packet proves that the indicated state has a refutation.
It does not assert anything about states with other initial choices.
A packet may itself be checked in pieces: refuting both outcomes of a
split refutes the state. -/
namespace Erdos151

def Closed34 (M : Fin 34 → ℕ) (S : Slots) : Prop :=
  ∃ t : Branch34, t.check M S = true

theorem demand34 {M : Fin 34 → ℕ} {S : Slots} (x y : Fin 34) (k : Fin 6)
    (ok : (demandAt false (maskEdge M) x y && (decide (k = 5) || S.freeFrom k)) = true)
    (steps : ∀ i ≤ k, Closed34 M ((S.take M i x).take M i y)) : Closed34 M S := by
  have ex (i : Fin 6) : ∃ t : Branch34, i ≤ k → t.check M ((S.take M i x).take M i y) = true := by
    by_cases small : i ≤ k
    · obtain ⟨t,h⟩ := steps i small
      exact ⟨t,fun _ => h⟩
    · exact ⟨.unused,fun b => (small b).elim⟩
  choose child rule using ex
  refine ⟨.demand x y k child,?_⟩
  rw [Branch34.check,Bool.and_eq_true]
  exact ⟨ok,decide_eq_true fun i h => .inr (.inr (rule i h))⟩

theorem split34 {M : Fin 34 → ℕ} {S : Slots} (a : Fin 6) (x : Fin 34)
    (yes : Closed34 M (S.take M a x)) (no : Closed34 M (S.skip a x)) : Closed34 M S := by
  obtain ⟨t,ht⟩ := yes
  obtain ⟨u,hu⟩ := no
  refine ⟨.split a x t u,?_⟩
  rw [Branch34.check,Bool.and_eq_true]
  exact ⟨ht,hu⟩

/-- Postfix encoding. For a split or cross, the residue modulo 204 records 34a+x.
An eight-set uses eight six-bit fields above the two mark indices.
Malformed packets cannot bypass the ordinary tree checker. -/
def packetStep (stack : List Branch34) (w : ℕ) : List Branch34 :=
  let a : Fin 6 := ⟨w / 34 % 6, Nat.mod_lt _ (by decide)⟩
  let x : Fin 34 := ⟨w % 34, Nat.mod_lt _ (by decide)⟩
  if w < 204 then
    match stack with
    | right :: left :: tail => .split a x left right :: tail
    | _ => [.unused]
  else if w < 408 then .cross a x :: stack
  else
    let b : Fin 6 := ⟨w % 6, Nat.mod_lt _ (by decide)⟩
    let c : Fin 6 := ⟨w / 6 % 6, Nat.mod_lt _ (by decide)⟩
    let v := fun j : ℕ => (⟨((w / 36) >>> (6 * j)) % 64 % 34,
      Nat.mod_lt _ (by decide)⟩ : Fin 34)
    .hit c b [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7] :: stack

def unpack34 (code : List ℕ) : Branch34 :=
  (code.foldl packetStep []).headD .unused

def lastGraph34 := extraMasks [(11,16),(2,18),(4,23)]

def lastStart34 := Slots.start 0x3fdd75f5d

def lastPick34 (S : Slots) (i : Fin 6) (x y : Fin 34) :=
  (S.take lastGraph34 i x).take lastGraph34 i y

end Erdos151
