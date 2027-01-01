import MathProofs.DyadicRank.StoredNetMomentPair

/-! Both feature tables read the original padded coordinates by local
vertex number. Correctness holds for every assignment of these wires,
before assuming that the coordinates factor a graph kernel. -/
noncomputable section
namespace DyadicRank.StoredNet
open StoredBuild (Wire vertex address)

def moments (q : ℕ) [Fact q.Prime] (b : ℕ) {n : ℕ} (s t : Finset (Fin n))
    (p R : ℕ) (hr : 1 ≤ R) : Net (Wire s t p p R) Unit :=
  Moment.pair (I := Wire s t p p R) (m := s.card) (n := t.card)
    q b (Nat.add_sub_of_le (Nat.div_le_self p 2)) hr
    (fun x => .inl (.inl false,vertex s x)) (fun y => .inl (.inl true,vertex t y))
    (fun x i k => .inr (address s t false (.inl x) i k))
    (fun y i k => .inr (address s t true (.inr y) i k))

set_option maxHeartbeats 1600000 in
theorem moments_spec {q b n p R : ℕ} [Fact q.Prime] (hq : q ≤ 2^b)
    (ho : (16 : ZMod q) ≠ 0) (s t : Finset (Fin n)) (hr : 1 ≤ R) :
    let d := R^(p/2)
    let e := R^(p-p/2)
    let S := s.card+t.card
    (moments q b s t p R hr).Valid (DualNumber (ZMod q)) ∧
    (moments q b s t p R hr).cost ≤ S*(d+e)*(3*p+6) +
      20*StoredFast.gridCost b d d S e + 2*d*e + (1+d*(2+e*6)) ∧
    ∀ v : Wire s t p p R → DualNumber (ZMod q),
      (moments q b s t p R hr).eval v () = Tape.Formula.value v (StoredBuild.direct s t p p R) := by
  obtain ⟨ha,hb,he⟩ := Moment.pair_spec (I := Wire s t p p R) (m := s.card) (n := t.card)
    hq ho (Nat.add_sub_of_le (Nat.div_le_self p 2)) hr
    (fun x => .inl (.inl false,vertex s x)) (fun y => .inl (.inl true,vertex t y))
    (fun x i k => .inr (address s t false (.inl x) i k))
    (fun y i k => .inr (address s t true (.inr y) i k))
  refine ⟨ha,hb,fun v => (he v).trans ?_⟩
  simp only [StoredBuild.direct,StoredBuild.addAll_eq,StoredBuild.mulAll_eq,
    StoredBuild.src,StoredBuild.dst,Tape.Formula.value,ite_true]

end DyadicRank.StoredNet
