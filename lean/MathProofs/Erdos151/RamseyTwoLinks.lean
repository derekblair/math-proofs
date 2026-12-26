import MathProofs.Erdos151.CliqueTwo
import MathProofs.Erdos151.RamseyFourSplit

/-! At one of two small centers, cover all maximal cliques that
avoid the other center. The choices depend only on the three
outsiders of this center and their contacts with the four-clique. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.TwoCenters

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {Q C : Finset V} {x y a b w : V}

structure Center (G : SimpleGraph V) (Q : Finset V) (x : V) : Prop where
  four : G.IsNClique 4 Q
  bad : ¬ Determined G Q
  mem : x ∈ Q
  low : (liveLink G univ x).card ≤ 6
  fail : ∀ y ∈ Q, x ≠ y → ¬ MissedIndependent G x y

theorem Center.pair (h : Center G Q x) (j : y ∈ Q) (ne : x ≠ y) :
    ∃ u ∈ outsiders G Q x, G.Adj y u ∧
      (∀ v ∈ outsiders G Q x, G.Adj y v → v = u) ∧ (outsiders G Q x).card = 3 ∧
      G.IsClique (↑((outsiders G Q x).erase u) : Set V) :=
  outside_pair h.four h.bad h.mem j ne h.low (h.fail y j ne)

/-- A missing member of Q fails to see some outsider in C. -/
theorem Center.missed (h : Center G Q x) (clique : G.IsClique (C : Set V))
    (maximal : ∀ z, (∀ v ∈ C, G.Adj z v) → z ∈ C) (xc : x ∈ C)
    (live : ∀ v ∈ C, ¬ Lone G x v) (j : y ∈ Q) (yc : y ∉ C) :
    ∃ v ∈ C, v ∈ outsiders G Q x ∧ ¬ G.Adj y v := by
  obtain ⟨v,i,no⟩ : ∃ v ∈ C, ¬ G.Adj y v := by
    by_contra! all
    exact yc (maximal y all)
  have out : v ∉ Q := fun k => no (h.four.1 j k (fun e => yc (e.symm ▸ i)))
  exact ⟨v,i,mem_outsiders.mpr ⟨clique xc i (fun e => out (e ▸ h.mem)),live v i,out⟩,no⟩

set_option maxHeartbeats 600000 in
/-- Two different contacts at y and a leave one outsider z. Select
a and z. A missed clique must have a second vertex of Q, hence at
most one outsider. That outsider misses both y and a and must be z. -/
theorem Center.separate (h : Center G Q x) (j : y ∈ Q) (xy : x ≠ y)
    (k : a ∈ Q) (xa : x ≠ a) (m : w ∈ outsiders G Q x) (yw : G.Adj y w)
    (aw : ¬ G.Adj a w) :
    ∃ z ∈ outsiders G Q x, ¬ G.Adj y z ∧ SideChoice G x y {a,z} := by
  obtain ⟨t,_,_,unique,size,p⟩ := h.pair j xy
  have wt := unique w m yw
  subst t
  obtain ⟨u,n,au,only,_,q⟩ := h.pair k xa
  have wu : w ≠ u := fun e => aw (e.symm ▸ au)
  obtain ⟨z,r,zw,zu,sees⟩ := FourSplit.third m n wu size p q
  have yz : ¬ G.Adj y z := fun e => zw (unique z r e)
  have az : ¬ G.Adj a z := fun e => zu (only z r e)
  have xz := (mem_outsiders.mp r).1
  have edge := h.four.1 h.mem k xa
  refine ⟨z,r,yz,?_,?_,?_,?_⟩
  · exact (ActiveCuts.one_independent G z).insert_of fun v i => by
      rw [mem_singleton.mp i]
      exact az
  · intro v i
    rw [mem_insert,mem_singleton] at i
    exact i.elim (fun e => e.symm ▸ edge) (fun e => e.symm ▸ xz)
  · rw [mem_insert,mem_singleton]
    exact fun i => i.elim (fun e => aw (e ▸ yw)) (fun e => (mem_outsiders.mp r).2.2 (e ▸ j))
  intro C clique maximal xc yc
  by_contra none
  have live (v) (i : v ∈ C) : ¬ Lone G x v := fun l => none ⟨v,i,Or.inl l⟩
  have ac : a ∉ C := fun i => none ⟨a,i,Or.inr (mem_insert_self _ _)⟩
  have zc : z ∉ C := fun i => none ⟨z,i,Or.inr (by simp)⟩
  obtain ⟨b,l,xb,bq⟩ : ∃ b ∈ C, x ≠ b ∧ b ∈ Q := by
    by_contra absent
    apply zc
    apply maximal
    intro v i
    by_cases e : x = v
    · rw [← e]
      exact xz.symm
    have d : v ∈ outsiders G Q x := mem_outsiders.mpr
      ⟨clique xc i e,live v i,fun vq => absent ⟨v,i,e,vq⟩⟩
    exact sees v d (fun eq => zc (eq.symm ▸ i))
  obtain ⟨v,i,d,no⟩ := h.missed clique maximal xc live j yc
  obtain ⟨s,o,f,miss⟩ := h.missed clique maximal xc live k ac
  obtain ⟨_,_,_,one,_⟩ := h.pair bq xb
  have same : s = v :=
    (one s f (clique l o (fun e => (mem_outsiders.mp f).2.2 (e ▸ bq)))).trans
      (one v d (clique l i (fun e => (mem_outsiders.mp d).2.2 (e ▸ bq)))).symm
  have sub : ({w,u} : Finset V) ⊆ outsiders G Q x := insert_subset m (singleton_subset_iff.mpr n)
  have small : (outsiders G Q x \ {w,u}).card ≤ 1 := by
    rw [card_sdiff_of_subset sub,card_pair_eq_two_iff.mpr wu,size] <;> decide
  have vd : v ∈ outsiders G Q x \ {w,u} := by
    refine mem_sdiff.mpr ⟨d,?_⟩
    rw [mem_insert,mem_singleton]
    exact fun e => e.elim (fun vw => no (vw.symm ▸ yw)) (fun vu => miss ((same.trans vu).symm ▸ au))
  have zd : z ∈ outsiders G Q x \ {w,u} := mem_sdiff.mpr ⟨r,by simp [zw,zu]⟩
  exact zc (card_le_one_iff.mp small vd zd ▸ i)

/-- The common outsider w sees all of Q except b. Select w. If
its edge to the contact of b exists, take b as well. Otherwise
take the contact. In either case the two choices are independent. -/
theorem Center.shared (h : Center G Q x) (j : y ∈ Q)
    (k : b ∈ Q) (xb : x ≠ b) (m : w ∈ outsiders G Q x) (yw : G.Adj y w)
    (bw : ¬ G.Adj b w) (all : ∀ v ∈ Q, ¬ G.Adj v w → v = b) :
    ∃ I, w ∈ I ∧ SideChoice G x y I := by
  obtain ⟨u,n,bu,only,_,p⟩ := h.pair k xb
  have wu : w ≠ u := fun e => bw (e.symm ▸ bu)
  have xw := (mem_outsiders.mp m).1
  have xu := (mem_outsiders.mp n).1
  have pick : ∃ z, G.Adj x z ∧ ¬ G.Adj w z ∧ y ≠ z ∧
      (G.Adj w u → b = z) ∧ (¬ G.Adj w u → u = z) := by
    by_cases e : G.Adj w u
    · exact ⟨b,h.four.1 h.mem k xb,fun f => bw f.symm,fun f => bw (f ▸ yw),
        fun _ => rfl,fun f => (f e).elim⟩
    exact ⟨u,xu,e,fun f => (mem_outsiders.mp n).2.2 (f ▸ j),
      fun f => (e f).elim,fun _ => rfl⟩
  obtain ⟨z,xz,wz,yz,yes,no⟩ := pick
  refine ⟨{w,z},mem_insert_self _ _,?_,?_,?_,?_⟩
  · exact (ActiveCuts.one_independent G z).insert_of fun v i => by
      rw [mem_singleton.mp i]
      exact wz
  · intro v i
    rw [mem_insert,mem_singleton] at i
    exact i.elim (fun e => e.symm ▸ xw) (fun e => e.symm ▸ xz)
  · simp [yw.ne,yz]
  intro C clique maximal xc yc
  by_contra none
  have live (v) (i : v ∈ C) : ¬ Lone G x v := fun l => none ⟨v,i,Or.inl l⟩
  have wc : w ∉ C := fun i => none ⟨w,i,Or.inr (mem_insert_self _ _)⟩
  have zc : z ∉ C := fun i => none ⟨z,i,Or.inr (by simp)⟩
  obtain ⟨v,i,miss⟩ : ∃ v ∈ C, ¬ G.Adj w v := by
    by_contra! good
    exact wc (maximal w good)
  by_cases vq : v ∈ Q
  · have vb := all v vq (fun f => miss f.symm)
    have bc : b ∈ C := vb ▸ i
    obtain ⟨t,l,d,_⟩ := h.missed clique maximal xc live j yc
    have tu := only t d (clique bc l (fun e => (mem_outsiders.mp d).2.2 (e ▸ k)))
    by_cases e : G.Adj w u
    · exact zc (yes e ▸ bc)
    exact zc (tu.trans (no e) ▸ l)
  have d : v ∈ outsiders G Q x := mem_outsiders.mpr
    ⟨clique xc i (fun e => vq (e ▸ h.mem)),live v i,vq⟩
  have vu : v = u := by
    by_contra ne
    exact miss (p (mem_erase.mpr ⟨wu,m⟩) (mem_erase.mpr ⟨ne,d⟩) (fun e => wc (e.symm ▸ i)))
  have uz := no (vu ▸ miss)
  exact zc (vu.trans uz ▸ i)

end Erdos151.TwoCenters
