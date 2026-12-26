import URMLevelBook

namespace URMForestLift.Reduction.Cut.Census
open Finset URMSignedRank.Fiber
open Summary.Bits.Program
variable {V X C : Type} [LinearOrder V] {A B U : Finset V}
    {need : Ranks V → Prop} {ok : X → Ranks V → Prop}

def choices (l r : Profile) (m : List Move) (out : Option (Profile → X)) : List X :=
  match out with
  | none => []
  | some f => (matchingPaths m (paths l r)).map f

theorem unique_weave {l r : Profile} {w z : Weft} (a : w ∈ weave l r) (b : z ∈ weave l r)
    (shape : w.map direction = z.map direction) : w = z := by
  obtain ⟨p,q⟩ := (weave_spec ..).mp a
  obtain ⟨i,j⟩ := (weave_spec ..).mp b
  exact chain_ext (p.trans i.symm) (q.trans j.symm) shape

/-- The code list and the weave list are both counted by position.
A required assignment selects a code, then a path within that code. -/
theorem Book.choices (a : A ⊆ U) (b : B ⊆ U) (l r : Profile)
    (codes : List C) (nd : codes.Nodup) (m : C → List Move) (inj : Function.Injective m)
    (emit : C → Option (Profile → X))
    (unique : ∀ x p q, ok x p → need q → splitAt A B p = splitAt A B q → Same U p q)
    (complete : ∀ p, need p → ∃ c ∈ codes, (emit c).isSome = true ∧
      ∃ w ∈ weave l r, seen w = m c ∧ splitAt A B p = w.map direction)
    (sound : ∀ c f, emit c = some f → ∀ w ∈ weave l r, seen w = m c →
      ∃ p, ok (f (bits w)) p ∧ splitAt A B p = w.map direction) :
    Book U need ok (codes.flatMap fun c => Census.choices l r (m c) (emit c)) := by
  let tag := fun c p => (emit c).isSome = true ∧
    ∃ w ∈ weave l r, seen w = m c ∧ splitAt A B p = w.map direction
  refine Book.blocks codes (fun c => Census.choices l r (m c) (emit c))
    (rel := (· ≠ ·)) nd tag ?_ complete ?_
  · rintro i _ j _ ne p q ⟨_,w,hw,sw,pw⟩ ⟨_,z,hz,sz,qz⟩ eq
    have same := unique_weave hw hz (pw.symm.trans ((eq.split a b).trans qz))
    exact ne (inj (sw.symm.trans ((congrArg seen same).trans sz)))
  intro c _
  cases he : emit c with
  | none =>
    apply Book.empty
    intro p hp
    have live := hp.2.1
    rw [he] at live
    exact Bool.false_ne_true live
  | some f =>
    rw [Census.choices,matching_weave,List.map_map]
    let ws := (weave l r).filter fun w => decide (seen w = m c)
    have mem (w) : w ∈ ws ↔ w ∈ weave l r ∧ seen w = m c := by
      simp only [ws,List.mem_filter,decide_eq_true_eq]
    have singleton (us : List Weft) :
        us.map (f ∘ bits) = us.flatMap (fun w => [f (bits w)]) := by
      induction us with
      | nil => rfl
      | cons w us ih => simp [ih]
    rw [singleton]
    refine Book.blocks ws (fun w => [f (bits w)]) (rel := (· ≠ ·))
      ((weave_distinct l r).filter _) (fun w p => splitAt A B p = w.map direction) ?_ ?_ ?_
    · exact fun i hi j hj ne _ _ pi qj eq => ne (unique_weave ((mem i).mp hi).1
        ((mem j).mp hj).1 (pi.symm.trans ((eq.split a b).trans qj)))
    · rintro p ⟨_,_,w,hw,sw,pw⟩
      exact ⟨w,(mem w).mpr ⟨hw,sw⟩,pw⟩
    · intro w hw
      obtain ⟨hit,test⟩ := (mem w).mp hw
      obtain ⟨p,good,pw⟩ := sound c f he w hit test
      have t : tag c p := ⟨by rw [he] <;> rfl,w,hit,test,pw⟩
      exact Book.one (p := p) ⟨⟨good,t⟩,pw⟩
        (fun q hq => unique _ _ _ good hq.1.1 (pw.trans hq.2.symm))

end URMForestLift.Reduction.Cut.Census
#print axioms URMForestLift.Reduction.Cut.Census.unique_weave
#print axioms URMForestLift.Reduction.Cut.Census.Book.choices
