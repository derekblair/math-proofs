import MathProofs.HasseJump.SixCycle
import MathProofs.HasseJump.Treewidth

/-! # Width of the six-cycle construction

Attach one bag with both endpoints and both private indices per arc,
then double all bags. This suffices for a linear parameter bound.
-/
namespace HasseJump.SixCycle
open Finset HasseTreedepth URMTreewidth

section Leaves
variable {I E : Type} {d : ℕ} (F : ElimForest I (fun _ _ => False) d) (host : E → I)

private def parent : I ⊕ E → Option (I ⊕ E)
  | .inl i => (F.parent i).map .inl
  | .inr e => some (.inl (host e))

private def attach : ElimForest (I ⊕ E) (fun _ _ => False) (d+1) where
  parent := parent F host
  depth := Sum.elim F.depth (fun e => F.depth (host e) + 1)
  depth_root := by
    rintro (i|e) h
    · exact F.depth_root i (by simpa [parent] using h)
    · simp [parent] at h
  depth_parent := by
    rintro (i|e) j h
    · rw [parent] at h
      obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp h
      exact F.depth_parent i p hp
    · rw [parent] at h
      cases Option.some.inj h
      rfl
  depth_le := by
    rintro (i|e)
    · exact Nat.le_succ_of_le (F.depth_le i)
    · exact Nat.succ_le_succ (F.depth_le _)
  comparable := fun _ _ h => False.elim h

private theorem leaf {i : I ⊕ E} {e : E} (h : Anc (parent F host) i (.inr e)) :
    i = .inr e := by
  rcases h.cases_tail with he | ⟨j,_,hj⟩
  · exact he
  · cases j with
    | inl k =>
      rw [parent] at hj
      obtain ⟨_,_,he⟩ := Option.map_eq_some_iff.mp hj
      contradiction
    | inr f => simp [parent] at hj

private theorem project {i j : I ⊕ E} (h : Anc (parent F host) i j) :
    Anc F.parent (Sum.elim id host i) (Sum.elim id host j) := by
  induction h with
  | refl => exact .refl
  | tail _prior hp ih =>
    rename_i k l
    cases k with
    | inl a =>
      rw [parent] at hp
      obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hp
      exact Relation.ReflTransGen.tail ih hb
    | inr e =>
      rw [parent] at hp
      cases Option.some.inj hp
      exact ih

private theorem ascend (i : I ⊕ E) (j : I) (h : Anc F.parent (Sum.elim id host i) j) :
    Anc (parent F host) i (.inl j) := by
  have lift {a b : I} (p : Anc F.parent a b) : Anc (parent F host) (.inl a) (.inl b) :=
    Relation.ReflTransGen.lift (p := fun x y => parent F host x = some y) Sum.inl
      (fun x y hxy => by simp [Function.onFun,parent,hxy]) _ _ p
  cases i with
  | inl a => exact lift h
  | inr e => exact Relation.ReflTransGen.head (b := Sum.inl (host e)) rfl (lift h)

end Leaves

variable {V : Type} [DecidableEq V] (D : Digraph V) {t : ℕ}

private def bags (T : Decomposition D.underlying.Adj t) :
    T.Node ⊕ ↥D.arcs → Finset (Index D)
  | .inl i => (T.bag i).image .inl
  | .inr e => {.inl e.val.1, .inl e.val.2, .inr (e,false), .inr (e,true)}

private theorem priv (T : Decomposition D.underlying.Adj t) (i : T.Node ⊕ ↥D.arcs)
    (e : ↥D.arcs) (b : Bool) :
    Sum.inr (e,b) ∈ bags D T i ↔ i = .inr e := by
  cases i <;> cases b <;> simp [bags,eq_comm]

private theorem small (T : Decomposition D.underlying.Adj t) (i : T.Node ⊕ ↥D.arcs) :
    (bags D T i).card ≤ max t 3 + 1 := by
  cases i with
  | inl k =>
    exact card_image_le.trans ((T.small k).trans (Nat.add_le_add_right (le_max_left _ _) 1))
  | inr e =>
    have h : (bags D T (.inr e)).card ≤ 4 := by
      apply (card_insert_le _ _).trans
      apply Nat.succ_le_succ
      apply (card_insert_le _ _).trans
      apply Nat.succ_le_succ
      exact (card_insert_le _ _).trans (by simp)
    omega

private theorem base_width (T : Decomposition D.underlying.Adj t) :
    TreewidthLE (fun i j => cross D i j ∨ cross D j i) (max t 3) := by
  classical
  letI : Finite T.Node := T.finite
  have anchor (e : ↥D.arcs) : ∃ i, e.val.1 ∈ T.bag i ∧ e.val.2 ∈ T.bag i :=
    T.edge _ _ (Or.inl e.property)
  choose host both using anchor
  let home : Index D → T.Node ⊕ ↥D.arcs :=
    Sum.elim (fun v => .inl (T.home v)) (fun p => .inr p.1)
  have orig (i : T.Node ⊕ ↥D.arcs) (v : V) (h : Sum.inl v ∈ bags D T i) :
      v ∈ T.bag (Sum.elim id host i) := by
    cases i with
    | inl k => simpa [bags] using h
    | inr e =>
      simp [bags] at h
      rcases h with rfl | rfl
      · exact (both e).1
      · exact (both e).2
  have inside (x y : Index D) (h : cross D x y) :
      ∃ i, x ∈ bags D T i ∧ y ∈ bags D T i := by
    obtain ⟨e,h⟩ := h
    refine ⟨.inr e,?_⟩
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [bags]
  refine ⟨⟨T.Node ⊕ ↥D.arcs,inferInstance,T.height+1,attach T.forest host,bags D T,
    small D T,home,?_,?_,?_,?_⟩⟩
  · rintro (v|⟨e,b⟩)
    · exact mem_image_of_mem _ (T.occurs v)
    · exact (priv D T _ e b).mpr rfl
  · rintro i (v|⟨e,b⟩) hx
    · exact ascend T.forest host i _ (T.above _ _ (orig i v hx))
    · rw [(priv D T i e b).mp hx]
      exact .refl
  · rintro i j x hx hij hj
    cases j with
    | inr e =>
      rw [← leaf T.forest host hij]
      exact hx
    | inl k =>
      rcases x with v | ⟨e,b⟩
      · exact mem_image_of_mem _ (T.connected _ k v (orig i v hx)
          (project T.forest host hij) (project T.forest host hj))
      · exact absurd (leaf T.forest host (e := e) hj) (by simp)
  · rintro x y (h|h)
    · exact inside x y h
    · obtain ⟨i,hy,hx⟩ := inside y x h
      exact ⟨i,hx,hy⟩

theorem width (h : TreewidthLE D.underlying.Adj t) :
    TreewidthLE (HasseAdj (rel D)) (max (2*t+1) 7) := by
  obtain ⟨T⟩ := h
  obtain ⟨U⟩ := base_width D T
  rw [show max (2*t+1) 7 = 2 * max t 3 + 1 by omega]
  refine ⟨doubleBags U (Equiv.refl _) _ ?_⟩
  intro x y hxy
  rcases hxy with hxy | hxy
  · exact hxy.1.2.2.imp_right Or.inl
  · exact hxy.1.2.2.imp Eq.symm Or.inr

end HasseJump.SixCycle
