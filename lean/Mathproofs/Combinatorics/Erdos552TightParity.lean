import Mathproofs.Combinatorics.Erdos552TightRows
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Odd tight neighborhoods force a genuine partner edge. -/
namespace Mathproofs.Erdos552TightPartnerDeletion

open scoped BigOperators

variable {V : Type*} [DecidableEq V] [Fintype V]
variable (G : Neighborhoods V)

private theorem even_involutive_finset (S : Finset V) (f : V → V)
    (closed : ∀ x ∈ S, f x ∈ S) (square : ∀ x ∈ S, f (f x)=x)
    (fixed : ∀ x ∈ S, f x≠x) : Even S.card := by
  classical
  let key := Fintype.equivFin V
  let p (x : V) := key x < key (f x)
  let P := S.filter p
  let Q := S.filter (fun x => ¬p x)
  have toQ (x : ↥P) : f x.val ∈ Q := by
    obtain ⟨hx,hlt⟩ := Finset.mem_filter.mp x.property
    apply Finset.mem_filter.mpr
    refine ⟨closed _ hx,?_⟩
    change ¬ key (f x.val) < key (f (f x.val))
    rw [square _ hx]
    exact not_lt_of_gt hlt
  have toP (x : ↥Q) : f x.val ∈ P := by
    obtain ⟨hx,hlt⟩ := Finset.mem_filter.mp x.property
    apply Finset.mem_filter.mpr
    refine ⟨closed _ hx,?_⟩
    change key (f x.val) < key (f (f x.val))
    rw [square _ hx]
    have hne : key (f x.val) ≠ key x.val := fun h => fixed _ hx (key.injective h)
    exact lt_of_le_of_ne (le_of_not_gt hlt) hne
  let e : ↥P ≃ ↥Q :=
    ⟨fun x => ⟨f x.val,toQ x⟩,fun x => ⟨f x.val,toP x⟩,
      fun x => Subtype.ext (square _ (Finset.mem_filter.mp x.property).1),
      fun x => Subtype.ext (square _ (Finset.mem_filter.mp x.property).1)⟩
  have eq : P.card = Q.card := by simpa only [Fintype.card_coe] using Fintype.card_congr e
  have sum : P.card+Q.card=S.card := Finset.card_filter_add_card_filter_not (s := S) p
  exact ⟨P.card,by omega⟩

namespace Neighborhoods

/-- Tightness means an actual single off-diagonal zero-common partner;
with q even and a full row this partner is adjacent. -/
theorem tight_partner_adj (q : ℕ) (evenQ : Even q) (v p : V)
    (full : (G.N v).card=q+1) (row : G.zeroRow v={p}) :
    p ∈ G.N v := by
  classical
  by_contra no
  have mate (x : V) (hx : x ∈ G.N v) : ∃ y, y ∈ G.N v ∧ y ∈ G.N x := by
    by_contra hh
    have dis : Disjoint (G.N v) (G.N x) :=
      Finset.disjoint_left.mpr (fun y hv hu => hh ⟨y,hv,hu⟩)
    have ne : x ≠ v := fun e => G.self v (e ▸ hx)
    have pp : x ∈ G.zeroRow v := (G.mem_zeroRow v x).mpr ⟨ne,dis⟩
    rw [row,Finset.mem_singleton] at pp
    exact no (pp ▸ hx)
  let f (x : V) := if hx : x ∈ G.N v then Classical.choose (mate x hx) else x
  have ff (x : V) (hx : x ∈ G.N v) :
      f x ∈ G.N v ∧ f x ∈ G.N x := by
    simpa only [f,dif_pos hx] using Classical.choose_spec (mate x hx)
  have sq (x : V) (hx : x ∈ G.N v) : f (f x)=x := by
    have h := ff x hx
    have y := ff (f x) h.1
    have ne : v ≠ f x := fun e => G.self v (e.symm ▸ h.1)
    exact G.codegree_one ne y.1 y.2 hx (G.symm h.2)
  have nf (x : V) (hx : x ∈ G.N v) : f x≠x := by
    intro e
    have h2 := (ff x hx).2
    rw [e] at h2
    exact G.self x h2
  obtain ⟨c,hc⟩ := even_involutive_finset (G.N v) f (fun x hx => (ff x hx).1) sq nf
  obtain ⟨b,hb⟩ := evenQ
  omega

end Neighborhoods

/-- No local commutation, partner adjacency, or row count assumed. The
remaining premises describe degrees and identify actual tight rows. -/
theorem weighted_delete_of_tight_rows (W Z : Finset V) (f : V → V)
    (z : V → ℕ) (q : ℕ) (x : V)
    (evenQ : Even q) (order : Fintype.card V+1=q*q+q)
    (full : Z ⊆ W) (low : ∀ v ∈ Z, f v ∉ W)
    (zFull : ∀ v ∈ W, z v=0)
    (degs : ∀ v, (G.N v).card+z v=q+1)
    (unitDeficit : z x=1)
    (active : x ∈ Z.image f)
    (tight : ∀ v ∈ Z, G.zeroRow v={f v}) :
    let S := G.N x \ Z
    ((G.survivors W S).card : ℤ)+(S.card : ℤ)*q ≥
      (W.card : ℤ)+(Z.image f).card+1-2*S.card := by
  have d (v : V) (hv : v ∈ Z) : (G.N v).card=q+1 := by
    simpa only [zFull v (full hv),Nat.add_zero] using degs v
  have adj (v : V) (hv : v ∈ Z) : f v ∈ G.N v :=
    G.tight_partner_adj q evenQ v (f v) (d v hv) (tight v hv)
  have zero (v : V) (hv : v ∈ Z) : Disjoint (G.N v) (G.N (f v)) := by
    have h : f v ∈ G.zeroRow v := by rw [tight v hv]; simp
    exact ((G.mem_zeroRow v (f v)).mp h).2
  have comm (u : V) (hu : u ∈ Z) (v : V) (hv : v ∈ Z) :
      f u ∈ G.N v → f v ∈ G.N u :=
    (G.tight_row_commutator q u v (f u) (f v) (d u hu) (d v hv)
      (tight u hu) (tight v hv)).mp
  exact G.weighted_delete W Z f z q x full low zFull degs unitDeficit active
    adj zero comm (G.zero_row_unit_identity z q x order degs unitDeficit)

/-- Bridge from a Mathlib simple graph without a four-distinct-vertex
cycle. The explicit orientation-free predicate is the usual C4-free one. -/
def ofSimpleGraph (H : SimpleGraph V) [DecidableRel H.Adj]
    (noFour : ∀ a b c d : V, a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
      H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d a → False) :
    Neighborhoods V where
  N := fun v => H.neighborFinset v
  self v := fun h => ((H.mem_neighborFinset _ _).mp h).ne rfl
  symm h := (H.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp h).symm
  codegree_one := by
    intro v w a b distinct ha haw hb hbw
    have va := (H.mem_neighborFinset _ _).mp ha
    have wa := (H.mem_neighborFinset _ _).mp haw
    have vb := (H.mem_neighborFinset _ _).mp hb
    have wb := (H.mem_neighborFinset _ _).mp hbw
    by_contra ne
    exact noFour v a w b va.ne distinct vb.ne wa.ne.symm ne wb.ne
      va wa.symm wb vb.symm

#print axioms Mathproofs.Erdos552TightPartnerDeletion.Neighborhoods.tight_partner_adj
#print axioms Mathproofs.Erdos552TightPartnerDeletion.weighted_delete_of_tight_rows
#print axioms Mathproofs.Erdos552TightPartnerDeletion.ofSimpleGraph

end Mathproofs.Erdos552TightPartnerDeletion
