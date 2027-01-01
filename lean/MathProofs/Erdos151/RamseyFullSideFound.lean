import MathProofs.Erdos151.RamseyFullSideLayout
import MathProofs.Erdos151.RamseyFullSideCheck
import MathProofs.Erdos151.RamseyFullSideWitness

/-! Decode a positive result of the second check. A shared bit
gives a common blank neighbor and so forbids an edge. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.FullSide

variable {A : SimpleGraph Point} {D P Q R : Finset Point}

private theorem avoids {F : Frame A D} {p : Index × Index} {n : ℕ} {z : Point}
    (code : ∀ i, i ∈ bits n ↔ A.Adj (F.f i) z) (no : misses p n = true) :
    ¬ A.Adj (F.f p.1) z ∧ ¬ A.Adj (F.f p.2) z := by
  constructor
  · intro e
    have bit : n.testBit p.1.val = true := (mem_filter.mp ((code p.1).mpr e)).2
    simp [misses,bit] at no
  intro e
  have bit : n.testBit p.2.val = true := (mem_filter.mp ((code p.2).mpr e)).2
  simp [misses,bit] at no

private theorem shared_bit {F : Frame A D} {S : Finset Point} {m n : ℕ} {x y : Point}
    (tf : TriangleFreeOn A S) (blank : ∀ i, F.f i ∈ S) (u : x ∈ S) (v : y ∈ S)
    (a : m ∈ masks) (b : n ∈ masks)
    (left : ∀ i, i ∈ bits m ↔ A.Adj (F.f i) x)
    (right : ∀ i, i ∈ bits n ↔ A.Adj (F.f i) y)
    (meet : overlap m n = true) : ¬ A.Adj x y := by
  obtain ⟨i,r,s⟩ := (meet_iff m a n b).mp meet
  exact tf (blank i) u v ((left i).mp r) ((right i).mp s)

theorem no_found {F : Frame A D} {g h k : List ℕ}
    (l : Layout F P g) (m : Layout F Q h) (n : Layout F R k)
    (cap : Thin A (D ∪ P ∪ Q ∪ R) 5)
    (dp : Disjoint D P) (dq : Disjoint D Q) (dr : Disjoint D R)
    (pq : Disjoint P Q) (pr : Disjoint P R) (qr : Disjoint Q R)
    (ip : Independent A P) (iq : Independent A Q) (test : found g h k = true) : False := by
  simp only [found,obstructionAt,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    and_assoc] at test
  obtain ⟨p,j,u,mu,ua,v,mv,vb,ab,⟨r,mr,rc,ac,cb⟩,⟨s,ms,sd,bd,da⟩,t,mt,te,ea,eb⟩ := test
  obtain ⟨a,ia,rfl⟩ := l.read u mu
  obtain ⟨b,ib,rfl⟩ := m.read v mv
  obtain ⟨c,ic,rfl⟩ := l.read r mr
  obtain ⟨d,id',rfl⟩ := m.read s ms
  obtain ⟨e,ie,rfl⟩ := n.read t mt
  obtain ⟨ne,off,_⟩ := pair_data.1 p (pair_data.2 p j)
  let S := D ∪ P ∪ Q ∪ R
  have blank (i) : F.f i ∈ S := mem_union_left _ (mem_union_left _ (mem_union_left _ (F.mem i)))
  have left : P ⊆ S := fun _ o => mem_union_left _ (mem_union_left _ (mem_union_right _ o))
  have mid : Q ⊆ S := fun _ o => mem_union_left _ (mem_union_right _ o)
  have last : R ⊆ S := fun _ o => mem_union_right _ o
  refine witness cap dp dq dr pq pr qr ip iq (F.mem p.1) (F.mem p.2)
    (fun eq => ne (F.inj eq)) (fun edge => off ((F.edge _ _).mp edge))
    ia ib ic id' ie (fun eq => ac (congrArg l.code eq)) (fun eq => bd (congrArg m.code eq))
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro z i
    simp only [mem_insert,mem_singleton] at i
    rcases i with i|i|i|i|i <;> subst z
    · exact avoids (F := F) (l.adj a ia) ua
    · exact avoids (F := F) (m.adj b ib) vb
    · exact avoids (F := F) (l.adj c ic) rc
    · exact avoids (F := F) (m.adj d id') sd
    exact avoids (F := F) (n.adj e ie) te
  · exact shared_bit (F := F) cap.tf blank (left ia) (mid ib) (l.valid a ia) (m.valid b ib)
      (l.adj a ia) (m.adj b ib) ab
  · exact shared_bit (F := F) cap.tf blank (left ic) (mid ib) (l.valid c ic) (m.valid b ib)
      (l.adj c ic) (m.adj b ib) cb
  · exact shared_bit (F := F) cap.tf blank (mid id') (left ia) (m.valid d id') (l.valid a ia)
      (m.adj d id') (l.adj a ia) da
  · exact shared_bit (F := F) cap.tf blank (last ie) (left ia) (n.valid e ie) (l.valid a ia)
      (n.adj e ie) (l.adj a ia) ea
  exact shared_bit (F := F) cap.tf blank (last ie) (mid ib) (n.valid e ie) (m.valid b ib)
    (n.adj e ie) (m.adj b ib) eb

end Erdos151.MarkSums.FullSide
