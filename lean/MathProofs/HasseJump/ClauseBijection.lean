import MathProofs.HasseJump.ClauseGraph

/-! # Unordered cliques and ordered slots determine one another -/

namespace HasseJump.WeightedCNF
open HasseTreedepth Param Finset

variable {k n w : ℕ} {rs : Rows}
variable {f : Level k w → Vertex k n w rs}

def Complete (f : Level k w → Vertex k n w rs) : Prop :=
  ∀ i j, i ≠ j → (graph k n w rs).Adj (f i) (f j)

theorem increasing (adj : Complete f) {u : Fin k → Fin n}
    (slots : ∀ i, f (.inl i) = .inl ⟨i,u i⟩) : StrictMono u := by
  intro i j lt
  have h := (wG_adj.mp (adj (.inl i) (.inl j) fun e => lt.ne (Sum.inl.inj e)).1).2
  rw [slots i,slots j,wAdjD_slot_slot,slotSlotD_eq_true] at h
  rcases h with ⟨_,good⟩ | ⟨bad,_⟩
  · exact good
  · exact False.elim ((not_lt_of_ge lt.le) bad)

theorem read_cert (lev : ∀ i, wlv (f i) = i) (adj : Complete f) {u : Fin k → Fin n}
    (slots : ∀ i, f (.inl i) = .inl ⟨i,u i⟩) (p : Pattern k w) :
    ∃ h : Valid rs (pack u p), f (.inr (0,.inr p)) = .inr (.inr ⟨pack u p,h⟩) := by
  obtain ⟨a,ok,e,_,ap⟩ := eq_cert_of_wlv (lev (.inr (0,.inr p)))
  have pad := (adj (.inr (0,.inl ())) (.inr (0,.inr p)) (by simp)).2.2
  rw [e] at pad
  have hm : Matches u a := by
    intro i
    have h := (wG_adj.mp (adj (.inl i) (.inr (0,.inr p)) (by simp)).1).2
    rw [slots i,e,wAdjD_slot_cert,slotCertD_eq_true] at h
    exact h
  have openEnds := ((WCertValidD_eq_true _ _ _ _ _ _ _ _ _ _ _).mp ok).2.2.1
  have eq : a = pack u p := (pack_unique (a := a) pad hm openEnds).trans (congrArg (pack u) ap)
  subst a
  exact ⟨ok,e⟩

variable (hw : 1 ≤ w) (wf : WellFormed w n rs)

theorem read_all (lev : ∀ i, wlv (f i) = i) (adj : Complete f) :
    ∃ u : Ordered k n rs, f = vertex hw wf u := by
  choose u slots using fun i : Fin k => eq_slot_of_wlv (lev (.inl i))
  have hu := increasing adj slots
  have cert := read_cert lev adj slots
  let v : Ordered k n rs := ⟨u,hu,models_of_packs wf hu (fun p => (cert p).choose)⟩
  refine ⟨v,?_⟩
  funext l
  rcases l with s | ⟨i, ⟨⟩ | p⟩
  · exact slots s
  · obtain ⟨⟨a,b,c⟩,_,e,_⟩ := eq_sel_of_wlv (lev (.inr (i,.inl ())))
    rw [e,vertex]
    apply congrArg Sum.inr
    apply congrArg Sum.inl
    apply Subtype.ext
    change (⟨a,b,c⟩ : WSelR 1 1 1) = ⟨0,0,0⟩
    rw [Subsingleton.elim a 0,Subsingleton.elim b 0,Subsingleton.elim c 0]
  · rw [Subsingleton.elim i 0]
    exact (cert p).choose_spec

theorem assemble_bijective : Function.Bijective (assemble (k := k) hw wf) := by
  classical
  constructor
  · intro u v eq
    apply Subtype.ext
    funext i
    have mem : vertex hw wf u (.inl i) ∈ (assemble hw wf v).val := by
      rw [← eq]
      exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
    obtain ⟨l,_,el⟩ := mem_image.mp mem
    have e : l = .inl i := by simpa only [level_vertex] using congrArg wlv el
    subst l
    rw [vertex,vertex] at el
    exact (congrArg SlotR.u (Sum.inl.inj el)).symm
  · intro t
    have diff (x y : Vertex k n w rs) (e : wlv x = wlv y) :
        ¬ (graph k n w rs).Adj x y := fun h => wG_not_adj_of_lv e h.1
    obtain ⟨g,lev,inj,mem,cov⟩ := exists_choice_of_clique_of_lv wlv diff t.property
    obtain ⟨u,rfl⟩ := read_all hw wf lev (adj_of_choice_of_lv t.property inj mem)
    refine ⟨u,Subtype.ext ?_⟩
    ext x
    change x ∈ univ.image (vertex hw wf u) ↔ x ∈ t.val
    simp only [mem_image,mem_univ,true_and]
    exact ⟨fun ⟨l,e⟩ => e ▸ mem l,cov x⟩

include hw wf in
theorem model_count (k : ℕ) :
    Nat.card (Models k n rs) = Nat.card (Cliques (graph k n w rs) (wcsKW 1 k w)) := by
  have e : Models k n rs ≃ Full k n w rs :=
    (Equiv.ofBijective _ forget_bijective).symm.trans
      (Equiv.ofBijective _ (assemble_bijective hw wf))
  have card : Fintype.card (Level k w) = wcsKW 1 k w := card_WLev k 1 w
  rw [← card]
  exact Nat.card_congr e

end HasseJump.WeightedCNF
