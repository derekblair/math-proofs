import URMCutCodes
import URMCutSound

namespace URMForestLift.Reduction.Cut
open Finset Summary.Bits Summary.Bits.Program URMTreewidth
variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {t n k m j : ℕ} {td l r : NiceTD V} {M : Finset (Sym2 V)}
    {f : V → Fin (t+1)} {x : Row (t+1) n m} {y : Row (t+1) k j}
    {u v : V} {ρ : V → ℚ} {φ ψ : ℚ ↪o ℚ}

theorem cert_safe (cert : IsRankCert G M ρ) (h : td.SubtreeValid G t) :
    Safe (original M ρ td) := by
  obtain ⟨s,run,ok⟩ := (Graph.pass_iff cert.1 cert.2.1).mpr cert
  obtain ⟨z,child⟩ := finite_run Graph.ends (Graph.data M ρ).weight (Graph.inputsAt M td)
  apply (original_safe M ρ td child).mpr
  apply Piece.childSafe (Graph.data M ρ) _ child run ok
  exact fun _ he => ⟨NiceTD.introEdges_subset_edgeSet h he.1,he.2⟩

theorem guided_bits (hm : IsMatching G M) (h : td.SubtreeValid G t)
    {O : Set (Sym2 V)} (ctx : td.CtxValid G O)
    (outside : G.edgeSet ⊆ (↑td.introEdges : Set (Sym2 V)) ∪ O)
    (fit : InjectiveOnBag td.bag f) {w : Sym2 V → ℤ} {p : Bundle (t+1)}
    (hp : p ∈ guided M w td f) : Covers td.bag f (M ∩ td.introEdges) p.state.2.2.2.1 := by
  rw [guided_eq hm w h ctx outside f fit] at hp
  exact (forced_selection h f fit (List.mem_filter.mp hp).1).1.bits

theorem Ready.vacant (a : Ready M td f x) (h : (NiceTD.introV u td).SubtreeValid G t)
    (fit : InjectiveOnBag (insert u td.bag) f) : x.1 (f u) = false := by
  by_contra! hit
  obtain ⟨v,eq⟩ := a.cover _ (by simpa using hit : x.1 (f u) = true)
  have old := (mem_inter.mp v.property).1
  exact h.1 ((fit v.val (mem_insert_of_mem old) u (mem_insert_self _ _) eq) ▸
    NiceTD.bag_subset_allVerts td old)

theorem Ready.permitted (a : Ready M td f x) (rep : Rep M td f x ρ φ)
    (h : (NiceTD.introE u v td).SubtreeValid G t) (fit : InjectiveOnBag td.bag f)
    (cov : Covers td.bag f (M ∩ td.introEdges) x.2.1)
    (cert : IsRankCert G M ρ) : Edge.Permitted x (f u) (f v) (Graph.flag M s(u,v)) := by
  intro yes
  have chosen : s(u,v) ∈ M := of_decide_eq_true yes
  have unused (z : V) (hz : z ∈ td.bag) (touch : z ∈ s(u,v)) : x.2.1 (f z) = false := by
    by_contra! bit
    obtain ⟨e,he,inc⟩ := mem_satVerts.mp ((cov.at_vertex fit hz).mp (by simpa using bit))
    have eq := cert.1.eq_of_mem_mem (mem_inter.mp he).1 chosen inc touch
    exact h.2.2.2.1 (eq ▸ (mem_inter.mp he).2)
  refine ⟨unused u h.2.1 (by simp),unused v h.2.2.1 (by simp),?_⟩
  have l := rep.ranks u (mem_inter.mpr ⟨h.2.1,mem_satVerts.mpr ⟨_,chosen,by simp⟩⟩)
  have r := rep.ranks v (mem_inter.mpr ⟨h.2.2.1,mem_satVerts.mpr ⟨_,chosen,by simp⟩⟩)
  have eq : (vertexRank x (f u) : ℚ) = (vertexRank x (f v) : ℚ) :=
    φ.injective (l.trans ((cert.2.1 u v chosen).trans r.symm))
  exact_mod_cast eq

theorem Ready.compatible (a : Ready M l f x) (d : Ready M r f y)
    (h : (NiceTD.join l r).SubtreeValid G t) (fit : InjectiveOnBag l.bag f)
    (lc : Covers l.bag f (M ∩ l.introEdges) x.2.1)
    (rc : Covers r.bag f (M ∩ r.introEdges) y.2.1)
    (hm : IsMatching G M) : Summary.Bits.Compatible x.1 (Summary.Bits.decode x) (Summary.Bits.decode y) := by
  intro i
  refine ⟨rfl,Bool.eq_iff_iff.mpr ?_,?_⟩
  · constructor
    · intro bit
      obtain ⟨z,rfl⟩ := d.cover i bit
      obtain ⟨hz,sat⟩ := mem_inter.mp z.property
      exact (a.active _ (h.1.symm ▸ hz)).mpr sat
    · intro bit
      obtain ⟨z,rfl⟩ := a.cover i bit
      obtain ⟨hz,sat⟩ := mem_inter.mp z.property
      exact (d.active _ (h.1 ▸ hz)).mpr sat
  · intro left
    change y.2.1 i = false
    by_contra! right
    obtain ⟨z,hz,ez,sat⟩ := (lc i).mp left
    obtain ⟨z',hz',ez',sat'⟩ := (rc i).mp (by simpa using right)
    have eq := fit z hz z' (h.1.symm ▸ hz') (ez.trans ez'.symm)
    subst z'
    obtain ⟨e,he,touch⟩ := mem_satVerts.mp sat
    obtain ⟨d,hd,inc⟩ := mem_satVerts.mp sat'
    have same := hm.eq_of_mem_mem (mem_inter.mp he).1 (mem_inter.mp hd).1 touch inc
    exact disjoint_left.mp h.2.2.1 (mem_inter.mp he).2 (same.symm ▸ (mem_inter.mp hd).2)

end URMForestLift.Reduction.Cut
#print axioms URMForestLift.Reduction.Cut.cert_safe
#print axioms URMForestLift.Reduction.Cut.guided_bits
#print axioms URMForestLift.Reduction.Cut.Ready.vacant
#print axioms URMForestLift.Reduction.Cut.Ready.permitted
#print axioms URMForestLift.Reduction.Cut.Ready.compatible
