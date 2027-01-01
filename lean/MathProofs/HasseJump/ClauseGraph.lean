import MathProofs.HasseJump.ClauseModels

/-! # The graph of a single conjunction of disjunctions

Keep the enumerated vertex type. Remove all edges incident with an
unpadded certificate. One selection level remains even at weight zero.
-/

namespace HasseJump.WeightedCNF
open HasseTreedepth Param Finset

abbrev Vertex (k n w : ℕ) (rs : Rows) := WVert k n 1 1 1 w (singleGate rs)
abbrev Level (k w : ℕ) := WLev k 1 w

def graph (k n w : ℕ) (rs : Rows) : SimpleGraph (Vertex k n w rs) where
  Adj x y := (wG k (singleGate rs) n 1 1 1 w).Adj x y ∧
    clean k n w (wnumD x) = true ∧ clean k n w (wnumD y) = true
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

variable {k n w : ℕ} {rs : Rows}

instance : DecidableRel (graph k n w rs).Adj := fun x y =>
  inferInstanceAs (Decidable ((wG k (singleGate rs) n 1 1 1 w).Adj x y ∧
    clean k n w (wnumD x) = true ∧ clean k n w (wnumD y) = true))

abbrev Ordered (k n : ℕ) (rs : Rows) :=
  {u : Fin k → Fin n // StrictMono u ∧ Satisfies rs (support u)}

def forgetOrder (u : Ordered k n rs) : Models k n rs :=
  ⟨support u.val,by rw [support,card_image_of_injective _ u.property.1.injective,
    card_univ,Fintype.card_fin],u.property.2⟩

theorem forget_bijective : Function.Bijective (forgetOrder (k := k) (n := n) (rs := rs)) := by
  constructor
  · intro u v h
    exact Subtype.ext (ordered_unique u.property.1 v.property.1 (congrArg Subtype.val h))
  · rintro ⟨s,hk,h⟩
    have e : support (s.orderEmbOfFin hk) = s := by
      rw [support,Finset.image_orderEmbOfFin_univ]
    exact ⟨⟨s.orderEmbOfFin hk,(s.orderEmbOfFin hk).strictMono,by rw [e]; exact h⟩,Subtype.ext e⟩

def selection (u : Ordered k n rs) : WSelV 1 1 1 (singleGate rs) :=
  ⟨⟨0,0,0⟩,(WSelValidD_eq_true _ _ _ _).mpr ⟨show 0 < 1 from Nat.zero_lt_one,
    can_select u.property.2⟩⟩

variable (hw : 1 ≤ w) (wf : WellFormed w n rs)

def vertex (u : Ordered k n rs) : Level k w → Vertex k n w rs
  | .inl s => .inl ⟨s,u.val s⟩
  | .inr (_, .inl _) => .inr (.inl (selection u))
  | .inr (_, .inr p) =>
    .inr (.inr ⟨pack u.val p,pack_valid hw wf u.property.1 u.property.2 p⟩)

theorem level_vertex (u : Ordered k n rs) (l : Level k w) : wlv (vertex hw wf u l) = l := by
  rcases l with s | ⟨i, ⟨⟩ | p⟩
  · rfl
  · rw [Subsingleton.elim i 0] <;> rfl
  · rw [Subsingleton.elim i 0] <;> rfl

theorem vertex_clean (u : Ordered k n rs) (l : Level k w) :
    clean k n w (wnumD (vertex hw wf u l)) = true := by
  rcases l with s | ⟨i, ⟨⟩ | p⟩
  · rfl
  · rfl
  · exact pack_padded u.val p

theorem vertex_adj (u : Ordered k n rs) (l r : Level k w) (h : l ≠ r) :
    (graph k n w rs).Adj (vertex hw wf u l) (vertex hw wf u r) := by
  refine ⟨wG_adj.mpr ⟨fun e => h (by rw [← level_vertex hw wf u l,e,level_vertex]),?_⟩,
    vertex_clean hw wf u l,vertex_clean hw wf u r⟩
  rcases l with s | ⟨i, ⟨⟩ | p⟩ <;> rcases r with t | ⟨j, ⟨⟩ | q⟩
  · rw [vertex,vertex,wAdjD_slot_slot,slotSlotD_eq_true]
    rcases lt_trichotomy s t with lt | eq | gt
    · exact Or.inl ⟨lt,u.property.1 lt⟩
    · exact False.elim (h (by rw [eq]))
    · exact Or.inr ⟨gt,u.property.1 gt⟩
  · rfl
  · rw [vertex,vertex,wAdjD_slot_cert,slotCertD_eq_true]
    exact slotCertP_certOf u.val q s
  · rw [wAdjD_symm] <;> rfl
  · exact False.elim (h (by rw [Subsingleton.elim i j]))
  · rfl
  · rw [wAdjD_symm,vertex,vertex,wAdjD_slot_cert,slotCertD_eq_true]
    exact slotCertP_certOf u.val p t
  · rw [wAdjD_symm] <;> rfl
  · rw [vertex,vertex,wAdjD_cert_cert,decide_eq_true_iff]
    exact Or.inr fun e => h (by rw [Subsingleton.elim i j,show p = q from e])

abbrev Full (k n w : ℕ) (rs : Rows) := Cliques (graph k n w rs) (Fintype.card (Level k w))

noncomputable def assemble (u : Ordered k n rs) : Full k n w rs := by
  classical
  have inj : Function.Injective (vertex hw wf u) :=
    fun l r h => by rw [← level_vertex hw wf u l,h,level_vertex]
  refine ⟨univ.image (vertex hw wf u),(SimpleGraph.isNClique_iff _).mpr ⟨?_,?_⟩⟩
  · intro x hx y hy ne
    obtain ⟨l,_,rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨r,_,rfl⟩ := mem_image.mp (mem_coe.mp hy)
    exact vertex_adj hw wf u l r fun e => ne (by rw [e])
  · rw [card_image_of_injective _ inj,card_univ]

end HasseJump.WeightedCNF
