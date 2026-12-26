import MathProofs.HasseJump.Treewidth

/-! # Attaching vertices along edges of a tree decomposition

Each fresh vertex receives its own leaf with two old endpoints. The
width condition is indexed by the fresh vertices, so it is vacuous if
there are none.
-/

namespace HasseJump.TriangleBags
open Finset HasseTreedepth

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

variable {X E : Type} {t : ℕ}

/-- Add one vertex per index, joined to the two indicated old endpoints. -/
def extend (G : X → X → Prop) (a b : E → X) : X ⊕ E → X ⊕ E → Prop
  | .inl x, .inl y => G x y
  | .inl x, .inr e => x = a e ∨ x = b e
  | .inr e, .inl x => x = a e ∨ x = b e
  | .inr _, .inr _ => False

theorem extend_symm {G : X → X → Prop} (a b : E → X)
    (sym : ∀ x y, G x y → G y x) :
    ∀ x y, extend G a b x y → extend G a b y x := by
  rintro (x|e) (y|f) h
  · exact sym x y h
  · exact h
  · exact h
  · exact h

theorem extend_width [Finite E] {G : X → X → Prop} (a b : E → X)
    (h : TreewidthLE G t) (edge : ∀ e, G (a e) (b e)) (room : ∀ _ : E, 2 ≤ t) :
    TreewidthLE (extend G a b) t := by
  classical
  obtain ⟨T⟩ := h
  letI : Finite T.Node := T.finite
  have anchor (e : E) : ∃ i, a e ∈ T.bag i ∧ b e ∈ T.bag i := T.edge _ _ (edge e)
  choose host both using anchor
  let B : T.Node ⊕ E → Finset (X ⊕ E) :=
    Sum.elim (fun i => (T.bag i).image Sum.inl) (fun e => {.inl (a e), .inl (b e), .inr e})
  let home : X ⊕ E → T.Node ⊕ E := Sum.elim (fun x => .inl (T.home x)) Sum.inr
  have fresh (i : T.Node ⊕ E) (e : E) : Sum.inr e ∈ B i ↔ i = .inr e := by
    cases i <;> simp [B,eq_comm]
  have old (i : T.Node ⊕ E) (x : X) (hx : Sum.inl x ∈ B i) :
      x ∈ T.bag (Sum.elim id host i) := by
    cases i with
    | inl k => simpa [B] using hx
    | inr e =>
      simp [B] at hx
      rcases hx with rfl | rfl
      · exact (both e).1
      · exact (both e).2
  have near (e : E) (x : X) (hx : x = a e ∨ x = b e) : Sum.inl x ∈ B (.inr e) := by
    rcases hx with rfl | rfl <;> simp [B]
  refine ⟨⟨T.Node ⊕ E,inferInstance,T.height+1,attach T.forest host,B,?_,home,?_,?_,?_,?_⟩⟩
  · rintro (i|e)
    · exact card_image_le.trans (T.small i)
    · have sz : (B (.inr e)).card ≤ 3 := by
        change ({Sum.inl (a e), Sum.inl (b e), Sum.inr e} : Finset (X ⊕ E)).card ≤ 3
        refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        exact (card_insert_le _ _).trans (by simp)
      exact sz.trans (Nat.succ_le_succ (room e))
  · rintro (x|e)
    · exact mem_image_of_mem _ (T.occurs x)
    · exact (fresh _ e).mpr rfl
  · rintro i (x|e) hx
    · exact ascend T.forest host i _ (T.above _ _ (old i x hx))
    · rw [(fresh i e).mp hx]
      exact .refl
  · intro i j x hx hij hj
    cases j with
    | inr e =>
      rw [← leaf T.forest host hij]
      exact hx
    | inl k =>
      cases x with
      | inl v =>
        exact mem_image_of_mem _ (T.connected _ k v (old i v hx)
          (project T.forest host hij) (project T.forest host hj))
      | inr e => exact absurd (leaf T.forest host (e := e) hj) (by simp)
  · rintro (x|e) (y|f) he
    · obtain ⟨i,hx,hy⟩ := T.edge x y he
      exact ⟨.inl i,mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩
    · exact ⟨.inr f,near f x he,(fresh _ f).mpr rfl⟩
    · exact ⟨.inr e,(fresh _ e).mpr rfl,near e y he⟩
    · exact False.elim he

end HasseJump.TriangleBags
