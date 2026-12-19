import MathProofs.Erdos151.Graph

/-! Edge coloring on a residual set. Augmentation always uses original lone edges. -/

noncomputable section
open Finset
open scoped Classical

namespace Erdos151

variable {V : Type*} {G A B : SimpleGraph V} {R S : Finset V}

/-- The two graphs partition the host edges on R. -/
structure GoodOn (G : SimpleGraph V) (R : Finset V) (A B : SimpleGraph V) : Prop where
  red : A ≤ G
  blue : B ≤ G
  redFree : TriangleFreeOn A R
  blueFree : TriangleFreeOn B R
  cover : ∀ ⦃x y⦄, x ∈ R → y ∈ R → G.Adj x y → A.Adj x y ∨ B.Adj x y
  disjoint : ∀ ⦃x y⦄, x ∈ R → y ∈ R → A.Adj x y → ¬ B.Adj x y

def ColorableOn (G : SimpleGraph V) (R : Finset V) : Prop :=
  ∃ A B, GoodOn G R A B

theorem GoodOn.flip (h : GoodOn G R A B) : GoodOn G R B A :=
  ⟨h.blue,h.red,h.blueFree,h.redFree,fun _ _ hx hy e => (h.cover hx hy e).symm,
   fun _ _ hx hy b a => h.disjoint hx hy a b⟩

def augment (G A : SimpleGraph V) : SimpleGraph V where
  Adj x y := A.Adj x y ∨ Lone G x y
  symm := ⟨fun _ _ e => e.imp SimpleGraph.Adj.symm (lone_symm G)⟩
  loopless := ⟨fun _ e => e.elim (fun ha => ha.ne rfl) (fun hl => hl.1.ne rfl)⟩

theorem augment_le (h : A ≤ G) : augment G A ≤ G := by
  intro x y e
  exact e.elim (fun ha => h ha) (fun hl => hl.1)

theorem augmented_triangleFree (h : A ≤ G) (t : TriangleFreeOn A R) :
    TriangleFreeOn (augment G A) R := by
  intro x y z hx hy hz xy xz yz
  have e := augment_le h xy
  have f := augment_le h xz
  have g := augment_le h yz
  exact t hx hy hz (xy.resolve_right fun l => l.2 ⟨z,f,g⟩)
    (xz.resolve_right fun l => l.2 ⟨y,e,g.symm⟩)
    (yz.resolve_right fun l => l.2 ⟨x,e.symm,f.symm⟩)

theorem free_of_independent (h : GoodOn G R A B) (sub : S ⊆ R)
    (hi : Independent (augment G A) S) : Free G S := by
  have other : ∀ ⦃x y⦄, x ∈ S → y ∈ S → G.Adj x y → B.Adj x y :=
    fun _ _ hx hy e => (h.cover (sub hx) (sub hy) e).resolve_left
      (fun a => hi hx hy (Or.inl a))
  exact ⟨fun _ _ _ hx hy hz xy xz yz => h.blueFree (sub hx) (sub hy) (sub hz)
    (other hx hy xy) (other hx hz xz) (other hy hz yz),
    fun _ _ hx hy l => hi hx hy (Or.inr l)⟩

theorem colorable_case [Fintype V] {k : ℕ} (bound : Forces V k)
    (h : ColorableOn G univ) : HasFree G k := by
  obtain ⟨A,B,c⟩ := h
  obtain ⟨S,hs,hi⟩ := bound _ (augmented_triangleFree c.red c.redFree)
  exact ⟨S,hs,free_of_independent c (subset_univ _) hi⟩

/-- A Ramsey input restricted to the residual, with no claim about its truth. -/
def RamseyOn (R : Finset V) (m k : ℕ) : Prop :=
  ∀ C : SimpleGraph V, TriangleFreeOn C R → ∀ U ⊆ R, U.card = m →
    ∃ I ⊆ U, I.card = k ∧ Independent C I

theorem degree_lower {m k d : ℕ} (hr : R.card = m + d) (ramsey : RamseyOn R m k)
    (tf : TriangleFreeOn A R) (bad : ∀ I ⊆ R, I.card = k + 1 → ¬ Independent A I)
    {v : V} (hv : v ∈ R) : d ≤ (neighborsIn A R v).card := by
  by_contra h
  let D := neighborsIn A R v
  have hD : D ⊆ R := filter_subset _ _
  have hn : v ∉ D := fun h => (mem_filter.mp h).2.ne rfl
  have hi : insert v D ⊆ R := insert_subset hv hD
  have enough : m ≤ (R \ insert v D).card := by
    rw [card_sdiff_of_subset hi, card_insert_of_notMem hn, hr]
    change ¬ d ≤ D.card at h
    omega
  obtain ⟨T,sub,size⟩ := exists_subset_card_eq enough
  obtain ⟨I,hI,hsize,ind⟩ := ramsey A tf T (sub.trans sdiff_subset) size
  have incl := hI.trans sub
  have out : ∀ x ∈ I, x ≠ v ∧ ¬ A.Adj v x := by
    intro x hx
    obtain ⟨hxr,hxout⟩ := mem_sdiff.mp (incl hx)
    exact ⟨fun e => hxout (mem_insert.mpr (.inl e)),
      fun a => hxout (mem_insert.mpr (.inr (mem_filter.mpr ⟨hxr,a⟩)))⟩
  have nv : v ∉ I := fun hv => (out v hv).1 rfl
  apply bad (insert v I) (insert_subset hv (incl.trans sdiff_subset))
    (by rw [card_insert_of_notMem nv, hsize])
  intro x y hx hy e
  rcases mem_insert.mp hx with rfl | hxi
  · rcases mem_insert.mp hy with rfl | hyi
    · exact e.ne rfl
    · exact (out y hyi).2 e
  rcases mem_insert.mp hy with rfl | hyi
  · exact (out x hxi).2 e.symm
  exact ind hxi hyi e

/-- At the retained vertex, count both augmented colors by union and intersection. -/
theorem combined_degree (h : GoodOn G R A B) {v : V} (hv : v ∈ R) :
    (neighborsIn (augment G A) R v).card + (neighborsIn (augment G B) R v).card =
      (neighborsIn G R v).card + (R.filter (Lone G v)).card := by
  let X := neighborsIn (augment G A) R v
  let Y := neighborsIn (augment G B) R v
  have union : X ∪ Y = neighborsIn G R v := by
    ext x
    simp only [X, Y, neighborsIn, mem_union, mem_filter]
    constructor
    · rintro (⟨hx,a⟩ | ⟨hx,b⟩)
      · exact ⟨hx,augment_le h.red a⟩
      · exact ⟨hx,augment_le h.blue b⟩
    · rintro ⟨hx,e⟩
      exact (h.cover hv hx e).imp (fun a => ⟨hx,Or.inl a⟩) (fun b => ⟨hx,Or.inl b⟩)
  have inter : X ∩ Y = R.filter (Lone G v) := by
    ext x
    simp only [X, Y, neighborsIn, mem_inter, mem_filter]
    constructor
    · rintro ⟨⟨hx,a⟩,_,b⟩
      exact ⟨hx, Classical.byContradiction fun nl =>
        h.disjoint hv hx (a.resolve_right nl) (b.resolve_right nl)⟩
    · rintro ⟨hx,l⟩
      exact ⟨⟨hx,Or.inr l⟩,hx,Or.inr l⟩
  rw [← union, ← inter, card_union_add_card_inter]

/-- Both protected-vertex arguments (orders 48 and 34) use the same test. -/
theorem protected_residual {m k d : ℕ} (hr : R.card = m + d) (ramsey : RamseyOn R m k)
    (color : ColorableOn G R) {v : V} (hv : v ∈ R)
    (cap : (neighborsIn G R v).card + (R.filter (Lone G v)).card < d + d) :
    ∃ S ⊆ R, S.card = k + 1 ∧ Free G S := by
  obtain ⟨A,B,c⟩ := color
  by_contra bad
  have lower : ∀ {X Y}, GoodOn G R X Y → d ≤ (neighborsIn (augment G X) R v).card := by
    intro X Y h
    apply degree_lower hr ramsey (augmented_triangleFree h.red h.redFree) _ hv
    intro I sub size ind
    exact bad ⟨I, sub, size, free_of_independent h sub ind⟩
  have red := lower c
  have blue := lower c.flip
  have sum := combined_degree c hv
  omega

theorem residual48 (hr : R.card = 48) (ramsey : RamseyOn R 41 10)
    (color : ColorableOn G R) {v : V} (hv : v ∈ R)
    (degree : (neighborsIn G R v).card ≤ 9)
    (lone : (R.filter (Lone G v)).card ≤ 4) :
    ∃ S ⊆ R, S.card = 11 ∧ Free G S :=
  protected_residual (d := 7) hr ramsey color hv (by omega)

theorem residual34 (hr : R.card = 34) (ramsey : RamseyOn R 28 8)
    (color : ColorableOn G R) {v : V} (hv : v ∈ R)
    (cap : (neighborsIn G R v).card + (R.filter (Lone G v)).card ≤ 11) :
    ∃ S ⊆ R, S.card = 9 ∧ Free G S :=
  protected_residual (d := 6) hr ramsey color hv (by omega)

end Erdos151
