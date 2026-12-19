import MathProofs.Erdos151.Ramsey32

/-! A spanning copy of the 129-edge graph on 34 vertices leaves room
for at most one extra edge. We check every place that edge can go and
transfer the nonextension certificates along arbitrary renumberings. -/
open Finset
namespace Erdos151

variable {q d : ℕ} {E : Fin q → Fin q → Bool} {L : Fin q → Finset (Fin d)}

/-- Conditions on Q alone, without labels or a choice of extension. -/
structure ResidualGraph (lo hi : ℕ) (X : Fin q → Finset (Fin q)) : Prop where
  loopless : ∀ x, x ∉ X x
  edge : ∀ x y, y ∈ X x → x ∈ X y ∧ Disjoint (X x) (X y)
  lower : 2 * lo ≤ ∑ i, (X i).card
  upper : ∑ i, (X i).card ≤ 2 * hi
  cap : ∀ I : Finset (Fin q), (∀ x ∈ I, Disjoint I (X x)) → I.card ≤ 8

set_option synthInstance.maxSize 2048 in
theorem residual_of_layer {full : Bool} {X : Fin q → Finset (Fin q)} {l r a b : ℕ}
    (ok : layerTest 9 l r a b X L full = true) : ResidualGraph a b X := by
  unfold layerTest at ok
  rw [decide_eq_true_eq] at ok
  obtain ⟨deg,edge,_,_,_,_,lower,upper,cap⟩ := ok
  exact ⟨fun x => (deg x).1,fun i j h => ⟨(edge i j h).1,(edge i j h).2.1⟩,
    lower,upper,fun I f => Nat.le_of_lt_succ (cap I f).1⟩

def arcs (E : Fin q → Fin q → Bool) : Finset (Fin q × Fin q) :=
  univ.filter fun t => E t.1 t.2 = true

theorem mem_arcs {x y : Fin q} : (x,y) ∈ arcs E ↔ E x y = true := by
  simp [arcs]

def reindexed (X : Fin q → Finset (Fin q)) (p : Fin q ≃ Fin q) (x y : Fin q) :=
  decide (p y ∈ X (p x))

theorem count_arcs (X : Fin q → Finset (Fin q)) (p : Fin q ≃ Fin q) :
    (arcs (reindexed X p)).card = ∑ i, (X i).card := by
  unfold arcs
  rw [card_filter,Fintype.sum_prod_type,← Equiv.sum_comp p (fun i => (X i).card)]
  apply sum_congr rfl
  intro i _
  simp only [reindexed,decide_eq_true_eq]
  rw [Equiv.sum_comp p (fun j => if j ∈ X (p i) then 1 else 0)]
  simp

def Contains34 (X : Fin 34 → Finset (Fin 34)) : Prop :=
  ∃ p : Fin 34 ≃ Fin 34, ∀ i j, bitGraph 34 base34 i j = true → p j ∈ X (p i)

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem facts34 :
    (arcs (bitGraph 34 base34)).card = 258 ∧
    (∀ i j, bitGraph 34 base34 i j = bitGraph 34 base34 j i) ∧
    none ∈ examples34.map Prod.fst ∧
    ∀ x y, x < y → need (bitGraph 34 base34) x y = true →
      some (x,y) ∈ examples34.map Prod.fst := by
  decide +kernel

theorem edge_gap {X : Fin q → Finset (Fin q)} {a b : ℕ} (h : ResidualGraph a b X)
    {p : Fin q ≃ Fin q} (sub : ∀ i j, E i j = true → p j ∈ X (p i))
    {x y : Fin q} (new : (x,y) ∈ arcs (reindexed X p) \ arcs E) :
    need E x y = true := by
  obtain ⟨m,no⟩ := mem_sdiff.mp new
  have miss : E x y = false := Bool.eq_false_iff.mpr fun e => no (mem_arcs.mpr e)
  have edge := of_decide_eq_true (mem_arcs.mp m)
  unfold need
  rw [decide_eq_true_eq]
  refine .inr ⟨miss,fun z => ?_⟩
  by_cases e : E x z = true
  · exact .inr (Bool.eq_false_iff.mpr (fun f =>
      disjoint_left.mp (h.edge _ _ edge).2 (sub _ _ e) (sub _ _ f)))
  · exact .inl (Bool.eq_false_iff.mpr e)

theorem ordered_extra {X : Fin q → Finset (Fin q)} {a b : ℕ} (h : ResidualGraph a b X)
    {p : Fin q ≃ Fin q} (sym : ∀ i j, E i j = E j i)
    (m : (arcs (reindexed X p) \ arcs E).Nonempty) :
    ∃ x y, x < y ∧ (x,y) ∈ arcs (reindexed X p) \ arcs E ∧
      (y,x) ∈ arcs (reindexed X p) \ arcs E := by
  obtain ⟨⟨x,y⟩,xy⟩ := m
  have e : p y ∈ X (p x) := of_decide_eq_true (mem_arcs.mp (mem_sdiff.mp xy).1)
  have rev : (y,x) ∈ arcs (reindexed X p) \ arcs E := by
    refine mem_sdiff.mpr ⟨mem_arcs.mpr (decide_eq_true (h.edge _ _ e).1),?_⟩
    rw [mem_arcs,sym]
    exact fun t => (mem_sdiff.mp xy).2 (mem_arcs.mpr t)
  rcases lt_trichotomy x y with l|rfl|l
  · exact ⟨x,y,l,xy,rev⟩
  · exact (h.loopless _ e).elim
  · exact ⟨y,x,l,rev,xy⟩

theorem covers34 {X : Fin 34 → Finset (Fin 34)} (h : ResidualGraph 117 130 X)
    (inside : Contains34 X) :
    ∃ v ∈ examples34.map Prod.fst, ∃ p, Represents X (variant34 v) p := by
  obtain ⟨p,s⟩ := inside
  obtain ⟨n,sym,base,all⟩ := facts34
  let A := arcs (bitGraph 34 base34)
  let B := arcs (reindexed X p)
  have sub : A ⊆ B := by
    rintro ⟨x,y⟩ e
    exact mem_arcs.mpr (decide_eq_true (s x y (mem_arcs.mp e)))
  by_cases add : (B \ A).Nonempty
  · obtain ⟨x,y,lt,f,g⟩ := ordered_extra (p := p) h sym add
    have gap := edge_gap h s f
    have eq : ({(x,y),(y,x)} : Finset _) = B \ A := by
      refine eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨f,singleton_subset_iff.mpr g⟩) ?_
      have ne : (x,y) ≠ (y,x) := fun d => lt.ne (congrArg Prod.fst d)
      rw [card_pair_eq_two_iff.mpr ne,card_sdiff_of_subset sub]
      have c : A.card = 258 := n
      have l : B.card ≤ 2 * 130 := (count_arcs X p).le.trans h.upper
      omega
    refine ⟨some (x,y),all _ _ lt gap,p,?_⟩
    intro i j
    have e : (i,j) ∈ B ↔ (i,j) ∈ A ∨ (i,j) ∈ ({(x,y),(y,x)} : Finset _) := by
      rw [eq,mem_sdiff]
      exact ⟨fun m => or_iff_not_imp_left.mpr (fun o => ⟨m,o⟩),fun a => a.elim (fun h => sub h) And.left⟩
    simpa only [B,A,mem_arcs,reindexed,decide_eq_true_eq,mem_insert,mem_singleton,
      Prod.mk.injEq,variant34,augmented34,Bool.or_eq_true,and_comm] using e.symm
  · refine ⟨none,base,p,?_⟩
    intro i j
    refine ⟨s i j,fun m => ?_⟩
    by_contra miss
    exact add ⟨(i,j),mem_sdiff.mpr
      ⟨mem_arcs.mpr (decide_eq_true m),fun e => miss (mem_arcs.mp e)⟩⟩

theorem reject34 {X : Fin 34 → Finset (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
    (inside : Contains34 X) (r : ℕ) : layerTest 9 6 r 117 130 X L = false := by
  cases h : layerTest 9 6 r 117 130 X L with
  | false => rfl
  | true =>
    obtain ⟨v,m,p,copy⟩ := covers34 (residual_of_layer h) inside
    obtain ⟨⟨w,C⟩,u,rfl⟩ := List.mem_map.mp m
    exact (no_labels (List.all_eq_true.mp check34 _ u) (rules_of_layer h copy)).elim

end Erdos151
