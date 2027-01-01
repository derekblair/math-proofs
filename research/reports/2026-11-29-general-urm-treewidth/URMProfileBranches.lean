import URMProfileHistory

namespace URMForestLift.Reduction.Summary.Bits.Program.Bundle
open URMChoice URMSignedRank.Fiber
variable {b : ℕ} {R : Type} [CommRing R] (X : R)

def activate (x : Fin b) (p : Bundle b) (c : ↥(Introduce.cells p.state.2.2)) : Bundle b :=
  let s := p.state.2.2
  ⟨key (Introduce.activate s x c),p.weight,p.degree,
    mergeProfiles (Introduce.oldValues s c) {Introduce.newValue s c} p.levels [[true]]⟩

theorem activate_spec (x : Fin b) (p : Bundle b) (ok : p.Sound)
    (hx : p.state.2.2.1 x = false) (c : ↥(Introduce.cells p.state.2.2)) :
    (activate x p c).Sound ∧ read X (activate x p c) =
      (key (Introduce.activate p.state.2.2 x c),times (read X p).2 (0,1)) := by
  obtain ⟨fit,eq⟩ := merge_spec (Introduce.oldValues p.state.2.2 c)
    {Introduce.newValue p.state.2.2 c} p.levels [[true]]
    (by rw [Introduce.old_count]; exact ok.1) (by simp [Valid,pins])
  have one : totalSign [[true]] = 1 := by simp [totalSign,URMSignedRank.Fiber.sign,free]
  rw [one,mul_one] at eq
  constructor
  · refine ⟨?_,?_⟩
    · change Valid (pinCount (canonical (Introduce.activate p.state.2.2 x c))) _
      rw [Introduce.active_count _ _ _ hx]
      exact fit
    · obtain ⟨h,unit⟩ := ok.2
      exact ⟨h,eq.trans unit⟩
  · simp [read,activate,times,eq]

def add (x : Fin b) (p : Bundle b) : List (Bundle b) :=
  if p.state.2.2.1 x then [] else p :: (insertCodes p.state.2.2).map (activate x p)

theorem add_spec (x : Fin b) (p : Bundle b) (ok : p.Sound) :
    Tracks X (add x p) (URMChoice.extend (read X p).2 (introduce x p.state)) := by
  cases hx : p.state.2.2.1 x with
  | true =>
    simp only [add,introduce,hx,if_true]
    exact nil X
  | false =>
    simp only [add,introduce,hx,Bool.false_eq_true,if_false,URMChoice.extend,List.map_cons]
    refine cons X ok (by simp [read,times]) ?_
    induction insertCodes p.state.2.2 with
    | nil => exact nil X
    | cons c cs ih =>
      obtain ⟨good,eq⟩ := activate_spec X x p ok hx c
      exact cons X good eq ih

def combine (p q : Bundle b) (c : ↥(RowJoin.orders p.state.2.2 q.state.2.2))
    (z : Output.Entry b) : Bundle b :=
  let s := p.state.2.2
  let t := q.state.2.2
  let L := RowJoin.leftValues s t c
  let R := RowJoin.rightValues s t c
  ⟨key z.2.2.1,p.weight + q.weight,p.degree + q.degree,
    trim (L ∪ R) (RowJoin.remaining s t c) (mergeProfiles L R p.levels q.levels)⟩

theorem combine_spec (p q : Bundle b) (hp : p.Sound) (hq : q.Sound)
    (c : ↥(RowJoin.orders p.state.2.2 q.state.2.2)) {z}
    (hz : RowJoin.combine p.state.2.2 q.state.2.2 c = some z) :
    (combine p q c z).Sound ∧ read X (combine p q c z) =
      ((finish 0 (1 : R) z).1,times (read X p).2 (times (read X q).2 (finish 0 1 z).2)) := by
  obtain ⟨l,r⟩ := RowJoin.side_counts p.state.2.2 q.state.2.2 c
  obtain ⟨vis,mul⟩ := merge_spec (RowJoin.leftValues p.state.2.2 q.state.2.2 c)
    (RowJoin.rightValues p.state.2.2 q.state.2.2 c)
    p.levels q.levels (by rw [l]; exact hp.1) (by rw [r]; exact hq.1)
  have proj := RowJoin.projection p.state.2.2 q.state.2.2 c hz
  obtain ⟨fit,eq⟩ := trim_spec _ _ proj.subset _ vis
  rw [mul,← proj.sign] at eq
  constructor
  · refine ⟨?_,?_⟩
    · change Valid (pinCount (canonical z.2.2.1)) _
      rw [proj.count]
      exact fit
    · obtain ⟨i,pi⟩ := hp.2
      obtain ⟨j,qj⟩ := hq.2
      let A := RowJoin.leftValues p.state.2.2 q.state.2.2 c ∪
        RowJoin.rightValues p.state.2.2 q.state.2.2 c
      let K := RowJoin.remaining p.state.2.2 q.state.2.2 c
      refine ⟨i+j+(A.card-K.card),?_⟩
      simp only [combine,eq,pi,qj,proj.sign,A,K,pow_add]
  · simp only [read,combine,finish,times,eq,Int.cast_mul,pow_add,add_zero]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    ring

def merge (p q : Bundle b) : List (Bundle b) :=
  (joinCodes p.state.2.2 q.state.2.2).filterMap fun c =>
    (RowJoin.combine p.state.2.2 q.state.2.2 c).map (combine p q c)

theorem merge_specification (p q : Bundle b) (hp : p.Sound) (hq : q.Sound) :
    Tracks X (merge p q)
      (URMChoice.extend (read X p).2 (URMChoice.extend (read X q).2 (join p.state q.state))) := by
  unfold merge URMChoice.extend join
  induction joinCodes p.state.2.2 q.state.2.2 with
  | nil => exact nil X
  | cons c cs ih =>
    cases hz : RowJoin.combine p.state.2.2 q.state.2.2 c with
    | none =>
      simpa only [List.filterMap_cons,hz,Option.map_none] using ih
    | some z =>
      obtain ⟨good,eq⟩ := combine_spec X p q hp hq c hz
      simp only [List.filterMap_cons,hz,Option.map_some,List.map_cons]
      exact cons X good eq ih

end URMForestLift.Reduction.Summary.Bits.Program.Bundle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Bundle.activate_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Bundle.add_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Bundle.combine_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Bundle.merge_specification
