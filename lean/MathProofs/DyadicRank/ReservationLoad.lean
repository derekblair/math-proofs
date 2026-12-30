import MathProofs.DyadicRank.ReservationRates

/-! Build the index once. A failed capacity check returns before
replay. The schedule uses measured counters and cursor values. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Reservation
open Route (Input)
open Scratch (padded)
variable {n p : ℕ} {N : Input n}

def bill (p : ℕ) (b : Growth.Source n) (s : Destination.State n (Lengths n)) :=
  let e := s.sink.out.heads.val
  let u := s.sink.out.data.val
  let base := if p = 0 then Neighbor.emptyFee n else
    Forward.cost n p b.raw b.used.val s.visits s.pushes s.touches u e
  (base,extra n p b.used.val s.visits s.pushes s.touches e)

theorem bill_eq (N : Input n) (p : ℕ) :
    bill p (Growth.source N p) (measure (padded N p) p).1 =
      (Forward.price N p,surcharge N p) := by
  obtain ⟨_,he,hu,_⟩ := measure_spec N p
  by_cases hp : p = 0
  · simp only [bill,he,Forward.price,surcharge,extra,ite_eq_left hp]
  obtain ⟨_,_,hv,hc,ht,_⟩ := Destination.dispatch_spec (counter n) N p (zero n)
  have hr := (Growth.source_spec N p).raw.trans (Forward.source_spec N hp).2
  have hd := (Growth.totals N p).1
  rw [Growth.length,ite_eq_right hp] at hd
  simp only [host,ite_eq_right hp,events_total,Forward.walks_eq,Forward.nodes_eq,
    Forward.touches_eq] at hv hc ht
  unfold measure at he hu ⊢
  simp only [bill,Forward.price,surcharge,ite_eq_right hp,he,hu,hr,hd,hv,hc,ht]

def request (N : Input n) (p : ℕ) := (measure (padded N p) p).1.sink.out

/-- The capacity test can supply new ends as well as the decision.
Neither the writer nor the commit runs on a failed test. -/
def stage {α β : Type} (N : Input n) (p : ℕ) (test : Lengths n → Bool × α)
    (init : α → Writer n) (commitResult : α → Lengths n → Writer n → β) :=
  let b := Growth.source N p
  let z := measure (Growth.view b) p
  let t := test z.1.sink.out
  if t.1 then
    let r := replayFrom (Growth.view b) p z.1 (init t.2)
    let c := bill p b z.1
    let setup := Growth.fee n b.used.val b.block.meter + Scratch.fee n p z.2.2 z.2.1
    some (commitResult t.2 z.1.sink.out r,c.1,setup+c.2)
  else none

theorem stage_eq {α β : Type} (N : Input n) (p : ℕ) (test : Lengths n → Bool × α)
    (init : α → Writer n) (commitResult : α → Lengths n → Writer n → β) :
    stage N p test init commitResult =
      let t := test (request N p)
      if t.1 then
        let w := replayFrom (padded N p) p (measure (padded N p) p).1 (init t.2)
        some (commitResult t.2 (request N p) w,Forward.price N p,
          Growth.surcharge N p + Scratch.surcharge N p + surcharge N p)
      else none := by
  obtain ⟨_,_,_,hs,hd⟩ := measure_spec N p
  have hb := bill_eq N p
  unfold padded at hs hd hb
  simp only [stage,request,padded,hb,hd,hs,Growth.surcharge,Scratch.surcharge]
  rfl

/-- A constant provider lends existing banks. -/
def load (provide : Lengths n → Banks n) (N : Input n) (p : ℕ) :=
  stage N p (fun k => let a := provide k; (fits a k,a)) start (fun _ _ w => w)

theorem load_eq (provide : Lengths n → Banks n)
    (ha : Enough (provide (request N p)) N p) :
    load provide N p = some (output (provide (request N p)) N p,Forward.price N p,
      Growth.surcharge N p + Scratch.surcharge N p + surcharge N p) := by
  have hf := (fits_iff _ N p).mpr ha
  change fits (provide (request N p)) (request N p) = true at hf
  rw [load,stage_eq]
  dsimp only
  rw [ite_eq_left hf]
  rfl

theorem load_none_iff (provide : Lengths n → Banks n) (N : Input n) (p : ℕ) :
    load provide N p = none ↔ ¬ Enough (provide (request N p)) N p := by
  by_cases h : Enough (provide (request N p)) N p
  · simp [load_eq provide h,h]
  · have hf := mt (fits_iff (provide (request N p)) N p).mp h
    change ¬ fits (provide (request N p)) (request N p) = true at hf
    refine ⟨fun _ => h,fun _ => ?_⟩
    rw [load,stage_eq]
    dsimp only
    rw [ite_eq_right hf]

end DyadicRank.Sieve.Pinned.Discovery.Reservation
