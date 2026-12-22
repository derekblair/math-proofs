import MathProofs.C10StrongClique.Profile
set_option maxHeartbeats 0
namespace C10HairyNineWitness
open Finset
abbrev V (r : ℕ) := Fin 9 ⊕ (Fin 9 × Fin r)
def core {r : ℕ} (i : Fin 9) : V r := Sum.inl i
def leaf {r : ℕ} (i : Fin 9) (j : Fin r) : V r := Sum.inr (i,j)
def Adj {r : ℕ} : V r → V r → Prop
  | .inl i, .inl j => i ≠ j
  | .inl i, .inr j => i = j.1
  | .inr i, .inl j => i.1 = j
  | .inr _, .inr _ => False
instance {r} (a b : V r) : Decidable (Adj a b) := by
  cases a <;> cases b <;> unfold Adj <;> infer_instance
def graph (r : ℕ) : SimpleGraph (V r) where
  Adj := Adj
  symm := ⟨by intro a b h; cases a <;> cases b <;> simp only [Adj] at * <;> tauto⟩
  loopless := ⟨by intro a; cases a <;> simp [Adj]⟩
instance (r : ℕ) : DecidableRel (graph r).Adj := fun _ _ => inferInstanceAs (Decidable (Adj _ _))

theorem degree_bound (r : ℕ) (x : V r) : (graph r).degree x ≤ 8+r := by
  classical
  let G := graph r
  cases x with
  | inl i =>
    let ce : Fin 9 ↪ V r := ⟨Sum.inl, fun _ _ e => Sum.inl.inj e⟩
    let pe : Fin r ↪ V r := ⟨leaf i,fun _ _ e => (Prod.mk.inj (Sum.inr.inj e)).2⟩
    let A := ((univ : Finset (Fin 9)).erase i).map ce
    let B := (univ : Finset (Fin r)).map pe
    have inc : G.neighborFinset (core i) ⊆ A ∪ B := by
      intro z hz
      have h := (G.mem_neighborFinset _ _).mp hz
      rcases z with j | ⟨j,v⟩
      · exact mem_union_left _ (mem_map.mpr ⟨j,mem_erase.mpr ⟨h.symm,mem_univ _⟩,rfl⟩)
      · change i=j at h
        subst j
        exact mem_union_right _ (mem_map.mpr ⟨v,mem_univ _,rfl⟩)
    have h := (card_le_card inc).trans (card_union_le A B)
    have ac : A.card = 8 := by
      dsimp [A]
      rw [card_map,card_erase_of_mem (mem_univ i)]
      decide
    have bc : B.card = r := by simp [B]
    rw [ac,bc] at h
    exact h
  | inr z =>
    have inc : G.neighborFinset (Sum.inr z) ⊆ {core z.1} := by
      intro y hy
      have h := (G.mem_neighborFinset _ _).mp hy
      rcases y with j | q
      · change z.1=j at h
        exact mem_singleton.mpr (congrArg core h.symm)
      · exact h.elim
    have h := card_le_card inc
    rw [card_singleton] at h
    exact h.trans (by omega)

abbrev Labels (r : ℕ) := { p : Fin 9 × Fin 9 // p.1 < p.2 } ⊕ (Fin 9 × Fin r)
def label {r : ℕ} : Labels r → Sym2 (V r)
  | .inl ⟨(i,j),_⟩ => s(core i,core j)
  | .inr (i,j) => s(core i,leaf i j)

theorem label_injective {r : ℕ} : Function.Injective (label (r := r)) := by
  intro a b h
  rcases a with ⟨⟨i,j⟩,ij⟩ | ⟨i,j⟩ <;> rcases b with ⟨⟨p,q⟩,pq⟩ | ⟨p,q⟩
  · simp only [label, Sym2.eq_iff, core, Sum.inl.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact (lt_asymm ij pq).elim
  · simp [label,core,leaf] at h
  · simp [label,core,leaf] at h
  · simp [label,core,leaf] at h ⊢
    tauto

theorem label_mem {r : ℕ} (a : Labels r) : label a ∈ (graph r).edgeFinset := by
  apply SimpleGraph.mem_edgeFinset.mpr
  rcases a with ⟨⟨i,j⟩,h⟩ | ⟨i,j⟩
  · exact h.ne
  · rfl

theorem card_lower (r : ℕ) : 36+9*r ≤ (graph r).edgeFinset.card := by
  let inj : Labels r ↪ (graph r).edgeFinset :=
    ⟨fun a => ⟨label a,label_mem a⟩, fun _ _ h => label_injective (congrArg Subtype.val h)⟩
  have h := Fintype.card_le_of_injective inj inj.injective
  have ex : Fintype.card { p : Fin 9 × Fin 9 // p.1 < p.2 } = 36 := by decide +kernel
  simpa only [Labels,Fintype.card_coe,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,ex] using h

theorem strong (r : ℕ) : ∀ a b c d : V r, (graph r).Adj a b → (graph r).Adj c d →
    a = c ∨ a = d ∨ b = c ∨ b = d ∨
    (graph r).Adj a c ∨ (graph r).Adj a d ∨ (graph r).Adj b c ∨ (graph r).Adj b d := by
  intro a b c d h j
  cases a <;> cases b <;> cases c <;> cases d
  all_goals simp [graph,Adj] at *
  all_goals tauto

private theorem adj_next : ∀ i : Fin 10, (SimpleGraph.cycleGraph 10).Adj i (i+1) := by decide
private theorem adj_prev : ∀ i : Fin 10, (SimpleGraph.cycleGraph 10).Adj i (i-1) := by decide
private theorem ne_prev_next : ∀ i : Fin 10, i+1 ≠ i-1 := by decide

theorem c10_free (r : ℕ) :
    ¬ ∃ x : V r, ∃ p : (graph r).Walk x x, p.IsCycle ∧ p.length = 10 := by
  intro hc
  obtain ⟨⟨f,hf⟩,inj⟩ := (SimpleGraph.cycleGraph_isContained_iff (by decide : 2<10)).mpr hc
  have is_core (i : Fin 10) : ∃ j : Fin 9, f i = core j := by
    cases hi : f i with
    | inl j => exact ⟨j,rfl⟩
    | inr p =>
      have ha := hf (adj_next i)
      have hb := hf (adj_prev i)
      rw [hi] at ha hb
      have unique (x : V r) (hx : (graph r).Adj (Sum.inr p) x) : x = core p.1 := by
        cases x with
        | inl a =>
          change p.1 = a at hx
          exact congrArg core hx.symm
        | inr a => exact hx.elim
      exact (ne_prev_next i (inj ((unique _ ha).trans (unique _ hb).symm))).elim
  choose g hg using is_core
  have gi : Function.Injective g := by
    intro a b e
    apply inj
    change f a = f b
    rw [hg,hg,e]
  have h := Fintype.card_le_of_injective g gi
  simp only [Fintype.card_fin] at h
  omega

theorem size (r : ℕ) : (graph r).edgeFinset.card = 36 + 9*r := by
  have all : (graph r).edgeFinset ⊆ univ.image (label (r := r)) := by
    intro f
    induction f using Sym2.inductionOn with
    | _ x y =>
      intro e
      have h := (graph r).mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp e)
      apply mem_image.mpr
      rcases x with i | ⟨i,t⟩ <;> rcases y with j | ⟨j,u⟩
      · change i ≠ j at h
        rcases lt_or_gt_of_ne h with l | l
        · exact ⟨.inl ⟨(i,j),l⟩,mem_univ _,rfl⟩
        · exact ⟨.inl ⟨(j,i),l⟩,mem_univ _,Sym2.eq_swap⟩
      · change i = j at h
        subst j
        exact ⟨.inr (i,u),mem_univ _,rfl⟩
      · change i = j at h
        subst j
        exact ⟨.inr (i,t),mem_univ _,Sym2.eq_swap⟩
      · exact False.elim h
  apply le_antisymm _ (card_lower r)
  have ex : Fintype.card { p : Fin 9 × Fin 9 // p.1 < p.2 } = 36 := by decide +kernel
  simpa only [card_univ,Labels,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,ex] using
    (card_le_card all).trans card_image_le

end C10HairyNineWitness
