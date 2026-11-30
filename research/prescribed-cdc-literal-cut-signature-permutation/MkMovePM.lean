import CutMoveTest
namespace TripodTerminal

private theorem pm_action (ps pm : Array Nat)
    (action : Id (MProd (Array UInt16) (MProd ByteArray ByteArray))) :
    (Id.run (do
      let ⟨_,hi,lo⟩ ← action
      pure (⟨ps,pm,lo,hi⟩ : Move))).pm = pm := by
  rcases action with ⟨a,hi,lo⟩
  rfl

set_option maxHeartbeats 300000 in
theorem mkMove_pm' (p : Array Nat) : (mkMove p).pm = (Array.range 16).map (perm p) := by
  unfold mkMove
  let pm := (Array.range 16).map (perm p)
  let ps := (Array.range 16).map (fun i => (perm p (if odd i then i+16 else i))%16)
  let vs := (Array.range 16).map (fun i => (perm p (if odd i then i else i+16))%16)
  let action : Id (MProd (Array UInt16) (MProd ByteArray ByteArray)) :=
    forIn [1:65536] ⟨#[0],(ByteArray.emptyWithCapacity 65536).push 0,
      (ByteArray.emptyWithCapacity 65536).push 0⟩ fun i r =>
      let a := r.1
      let x := r.2
      let hi := x.1
      let lo := x.2
      let l := i &&& (i-1)
      let q := (i-l).log2
      let z := a[l]! ||| ((1 : UInt16) <<< vs[q]!.toUInt16)
      let a := a.push z
      let lo := lo.push z.toUInt8
      let hi := hi.push ((z >>> 8).toUInt8)
      do
        pure PUnit.unit
        pure (ForInStep.yield ⟨a,hi,lo⟩)
  exact pm_action ps pm action

#print axioms mkMove_pm'
end TripodTerminal
