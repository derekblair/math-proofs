import MathProofs.C10StrongClique.Ports.Extra
import MathProofs.C10StrongClique.Exterior

/-! Six centers saturate the degree cap. Once the leaf pairs are independent,
any selected edge missing the centers forces all six leaves to have the
same exterior neighbor. Two such neighbors give a ten-cycle. -/

namespace C10Profile.Ports.Cap6
open Finset

variable {V : Type} {G H : SimpleGraph V} {c : P 1 ↪ V}

private theorem unique (m : Model G H c (graph hairy) (fun _ _ => true)) (free : Free G)
    {z w : V} (oz : ∀ x, z ≠ c x) (ow : ∀ x, w ≠ c x)
    (a : ∀ i, G.Adj z (c (side i true))) (b : ∀ i, G.Adj w (c (side i true))) :
    z = w := by
  by_contra ne
  let v : Fin 8 → P 1 := ![1,0,2,4,6,8,9,11]
  let t : Fin 10 → Fin 10 := ![0,2,3,4,5,6,7,8,1,9]
  have iv : Function.Injective v := by unfold v Function.Injective; decide
  have it : Function.Injective t := by unfold t Function.Injective; decide
  let p : Fin 9 → V := Fin.cons w (c ∘ v)
  have ip : Function.Injective p := Fin.cons_injective_of_injective
    (fun ⟨_,e⟩ => ow _ e.symm) (c.injective.comp iv)
  have hp (i : Fin 9) : z ≠ p i := by
    cases i using Fin.cases with
    | zero => exact ne
    | succ i => rw [show p = Fin.cons w (c ∘ v) from rfl,Fin.cons_succ]; exact oz _
  have iq : Function.Injective (Fin.cons z p : Fin 10 → V) :=
    Fin.cons_injective_of_injective (fun ⟨i,e⟩ => hp i e.symm) ip
  apply Fan.ring free _ (iq.comp it)
  intro i
  fin_cases i
  · exact a 0
  · exact m.low 1 0 (by decide)
  · exact m.low 0 2 (by decide)
  · exact m.low 2 4 (by decide)
  · exact m.low 4 6 (by decide)
  · exact m.low 6 8 (by decide)
  · exact m.low 8 9 (by decide)
  · exact (b 4).symm
  · exact b 5
  · exact (a 5).symm

variable [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem last (m : Model G H c (graph hairy) (fun _ _ => true))
    (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G) (cap : ∀ x, G.degree x ≤ 6) :
    H.edgeFinset.card ≤ 28 := by
  classical
  by_cases more : ∃ i j : Fin 6, i < j ∧ G.Adj (c (side i true)) (c (side j true))
  · obtain ⟨i,j,h,e⟩ := more
    apply sound sub strong free cap _ (c := c) _ (extra_valid i j h)
    refine ⟨?_,m.high,m.pair,m.cover⟩
    intro u v a
    unfold setEdge at a
    split at a
    · rcases ‹_ ∨ _› with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact e
      · exact e.symm
    exact m.low u v a
  have clique : ∀ i j : Fin 6, i ≠ j →
      graph (n := 1) hairy (side i false) (side j false) = true := by decide +kernel
  let F : Fan G H 6 := {
    c := ⟨fun i => c (side i false),fun i j e =>
      (show Function.Injective (fun i => side (n := 1) i false) by
        unfold Function.Injective; decide) (c.injective e)⟩
    l := ⟨fun i => c (side i true),fun i j e =>
      (show Function.Injective (fun i => side (n := 1) i true) by
        unfold Function.Injective; decide) (c.injective e)⟩
    sep := fun i j e =>
      (show ∀ i j, side (n := 1) i false ≠ side j true by decide) i j (c.injective e)
    clique := fun i j ne => m.low _ _ (clique i j ne)
    spoke := m.pair }
  have indep (i j) : ¬ G.Adj (F.l i) (F.l j) := by
    intro h
    rcases lt_trichotomy i j with l|e|r
    · exact more ⟨i,j,l,h⟩
    · exact h.ne (congrArg F.l e)
    · exact more ⟨j,i,r,h.symm⟩
  have split (x : P 1) : ∃ i, c x = F.c i ∨ c x = F.l i := by
    obtain ⟨i,h⟩ := (show ∀ x : P 1, ∃ i, x = side i false ∨ x = side i true by decide) x
    exact ⟨i,h.imp (congrArg c) (congrArg c)⟩
  have full (i) (z : V) (oz : F.Out z) (iz : H.Adj (F.l i) z) :
      (∀ x, z ≠ c x) ∧ ∀ j, G.Adj z (F.l j) := by
    have nl (j) : z ≠ F.l j := fun e => indep i j (e ▸ sub iz)
    constructor
    · intro x e
      obtain ⟨j,h|h⟩ := split x
      · exact oz j (e.trans h)
      · exact nl j (e.trans h)
    intro j
    by_cases eq : i = j
    · subst j; exact (sub iz).symm
    rcases F.meet sub strong (F.leaf_out i) oz iz j with h|h|h|h
    · have := F.core_cap sub cap j (F.leaf_out i) (fun e => eq (F.l.injective e)) h
      omega
    · exact (indep i j h).elim
    · have := F.core_cap sub cap j oz (nl j) h
      omega
    · exact h
  let Z := {z : V | F.Out z ∧ ∃ i, H.Adj (F.l i) z}
  have one : Z.toFinset.card ≤ 1 := by
    apply card_le_one.mpr
    intro z hz w hw
    obtain ⟨oz,i,iz⟩ := Set.mem_toFinset.mp hz
    obtain ⟨ow,j,jw⟩ := Set.mem_toFinset.mp hw
    obtain ⟨u,a⟩ := full i z oz iz
    obtain ⟨v,b⟩ := full j w ow jw
    exact unique m free u v a b
  let B := (univ ×ˢ Z.toFinset).image fun p : Fin 6 × V => s(F.l p.1,p.2)
  have pay (x y : V) (ox : F.Out x) (oy : F.Out y) (xy : H.Adj x y) (hx : ∃ i, x = c i) :
      s(x,y) ∈ B := by
    obtain ⟨u,e⟩ := hx
    obtain ⟨i,h|h⟩ := split u
    · exact (ox i (e.trans h)).elim
    rw [e.trans h] at xy ⊢
    exact mem_image.mpr ⟨(i,y),mem_product.mpr ⟨mem_univ _,Set.mem_toFinset.mpr
      ⟨oy,i,xy⟩⟩,rfl⟩
  have bound := F.count sub cap B (by
    intro x y ox oy xy
    rcases m.cover xy with a|b
    · exact pay x y ox oy xy a
    · rw [Sym2.eq_swap]; exact pay y x oy ox xy.symm b)
  have bc : B.card ≤ (univ ×ˢ Z.toFinset : Finset (Fin 6 × V)).card := card_image_le
  rw [card_product,card_univ,Fintype.card_fin] at bc
  rw [show Nat.choose 6 2 = 15 by decide] at bound
  omega

end C10Profile.Ports.Cap6
