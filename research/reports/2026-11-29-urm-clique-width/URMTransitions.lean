import URMRun

namespace URMPortEncoding.Machine
variable {L V : Type*} [DecidableEq L]

def rename (s : Finset L) (f : L → L) : Option (Finset L) :=
  if (s.image f).card = s.card then some (s.image f) else none

def legal (s t : Finset L) (r : Finset (L × L)) : Bool :=
  decide ((∀ e ∈ r, e.1 ∈ s ∧ e.2 ∈ t) ∧
    (∀ e ∈ r, ∀ d ∈ r, e.1 = d.1 ↔ e.2 = d.2))

def fork (s t : Finset L) (r : Finset (L × L)) : Option (Finset L) :=
  let u := s \ r.image Prod.fst
  let v := t \ r.image Prod.snd
  if legal s t r ∧ Disjoint u v then some (u ∪ v) else none

def Tracks (p : V → V) (A : Set V) (a : V → L) (s : Finset L) :=
  Set.InjOn a {x | OpenAt p A x} ∧ ∀ i, i ∈ s ↔ ∃ x, OpenAt p A x ∧ a x = i

variable {p : V → V} {A B : Set V} {a b : V → L} {s t : Finset L}

theorem rename_spec (h : Tracks p A a s) (f : L → L) (u : Finset L) :
    rename s f = some u ↔ Tracks p A (f ∘ a) u := by
  have eq (i : L) : i ∈ s.image f ↔ ∃ x, OpenAt p A x ∧ (f ∘ a) x = i := by
    simp only [Finset.mem_image, h.2, Function.comp_apply]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,e⟩
      exact ⟨x,hx,e⟩
    · rintro ⟨x,hx,e⟩
      exact ⟨_,⟨x,hx,rfl⟩,e⟩
  unfold rename
  constructor
  · intro e
    split at e
    · rename_i card
      have inj := Finset.card_image_iff.mp card
      cases e
      exact ⟨fun x hx y hy k => h.1 hx hy (inj ((h.2 _).mpr ⟨x,hx,rfl⟩)
        ((h.2 _).mpr ⟨y,hy,rfl⟩) k), eq⟩
    · contradiction
  · intro k
    have inj : Set.InjOn f (↑s : Set L) := by
      intro i hi j hj e
      obtain ⟨x,hx,rfl⟩ := (h.2 i).mp hi
      obtain ⟨y,hy,rfl⟩ := (h.2 j).mp hj
      exact congrArg a (k.1 hx hy e)
    rw [ite_eq_left (Finset.card_image_iff.mpr inj), show s.image f = u from Finset.ext fun i => (eq i).trans (k.2 i).symm]

theorem legal_spec (r : Finset (L × L)) :
    legal s t r = true ↔ (∀ e ∈ r, e.1 ∈ s ∧ e.2 ∈ t) ∧
      Partial (fun i j => (i,j) ∈ r) := by
  simp only [legal, decide_eq_true_eq]
  exact and_congr_right fun _ => ⟨fun h _ _ _ _ e d => h _ e _ d,
    fun h e he d hd => h (i := e.1) (j := e.2) (k := d.1) (l := d.2) he hd⟩


theorem residual (h : Tracks p A a s) (d : Disjoint A B) (used : Finset L)
    (hu : ∀ i, i ∈ used ↔ ∃ x ∈ A, p x ∈ B ∧ a x = i) (i : L) :
    i ∈ s \ used ↔ ∃ x ∈ A, OpenAt p (A ∪ B) x ∧ a x = i := by
  rw [Finset.mem_sdiff, h.2, hu]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,n⟩
    exact ⟨x,hx.1,⟨Or.inl hx.1, fun e => e.elim hx.2
      (fun k => n ⟨x,hx.1,k,rfl⟩)⟩,rfl⟩
  · rintro ⟨x,hx,o,rfl⟩
    have ox : OpenAt p A x := ⟨hx, fun e => o.2 (Or.inl e)⟩
    refine ⟨⟨x,ox,rfl⟩, ?_⟩
    rintro ⟨y,hy,k,e⟩
    have eq : y = x := h.1 ⟨hy,Set.disjoint_right.mp d k⟩ ox e
    exact o.2 (Or.inr (eq ▸ k))
end URMPortEncoding.Machine
