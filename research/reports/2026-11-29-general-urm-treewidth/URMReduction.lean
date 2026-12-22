import URMRecompression

namespace URMForestLift.Reduction
variable {E V W : Type} [LinearOrder E] [LinearOrder V] [LinearOrder W]

structure Tree (E V : Type) where
  vertices : Finset V
  edges : Finset E
  ends : E → V × V
  inside : ∀ e ∈ edges, (ends e).1 ∈ vertices ∧ (ends e).2 ∈ vertices
  bridge : ∀ i ∈ edges, ¬ Path ends (fun e => e ∈ edges ∧ e ≠ i) (ends i).1 (ends i).2

variable (g : Tree E V)

def incident (x : V) := g.edges.filter fun e => (g.ends e).1 = x ∨ (g.ends e).2 = x

theorem distinct (i : E) (hi : i ∈ g.edges) : (g.ends i).1 ≠ (g.ends i).2 := by
  intro h
  apply g.bridge i hi
  rw [h]
  exact .refl

def squash (x y z : V) := if z = x then y else z

theorem pull (i : E) (x y : V) (h : g.ends i = (x,y) ∨ g.ends i = (y,x))
    (s : E → Prop) (hi : s i) (z : V) : Path g.ends s z (squash x y z) := by
  unfold squash
  split
  · subst z
    have a := direct (p := g.ends) i hi
    rcases h with h|h
    · rw [h] at a
      exact a
    · rw [h] at a
      exact reversePath a
  · exact .refl

def contract (i : E) (hi : i ∈ g.edges) (x y : V)
    (h : g.ends i = (x,y) ∨ g.ends i = (y,x)) : Tree E V where
  vertices := g.vertices.erase x
  edges := g.edges.erase i
  ends e := (squash x y (g.ends e).1, squash x y (g.ends e).2)
  inside e he := by
    have a := g.inside i hi
    have d := distinct g i hi
    have b : y ∈ g.vertices ∧ y ≠ x := by
      rcases h with h|h <;> rw [h] at a d <;> simp at a d <;> grind
    have keep : ∀ z ∈ g.vertices, squash x y z ∈ g.vertices.erase x := by
      intro z hz
      simp only [Finset.mem_erase, squash]
      split <;> grind
    have c := g.inside e (Finset.mem_erase.mp he).2
    exact ⟨keep _ c.1,keep _ c.2⟩
  bridge j hj path := by
    obtain ⟨ne,hj⟩ := Finset.mem_erase.mp hj
    have a := pull g i x y h (fun e => e ∈ g.edges ∧ e ≠ j) ⟨hi,Ne.symm ne⟩
    apply g.bridge j hj
    refine (a _).trans (Relation.ReflTransGen.trans ?_ (reversePath (a _)))
    apply transport id _ path
    intro e he
    exact (reversePath (a _)).trans ((direct e ⟨(Finset.mem_erase.mp he.1).2,he.2⟩).trans (a _))

theorem edgeBound : g.edges.card ≤ g.vertices.card := by
  by_cases h : g.edges.Nonempty
  · obtain ⟨i,hi⟩ := h
    have ih := edgeBound (contract g i hi _ _ (Or.inl (Prod.eta (g.ends i)).symm))
    simp only [contract, Finset.card_erase_of_mem hi,
      Finset.card_erase_of_mem (g.inside i hi).1] at ih
    have := Finset.card_pos.mpr (show g.vertices.Nonempty from ⟨_,(g.inside i hi).1⟩)
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]
termination_by g.edges.card
decreasing_by exact Finset.card_erase_lt_of_mem hi

theorem degreeSum : ∑ x ∈ g.vertices, (incident g x).card = 2 * g.edges.card := by
  simp only [incident, Finset.card_filter]
  rw [Finset.sum_comm]
  have each : ∀ e ∈ g.edges, (∑ x ∈ g.vertices,
      if (g.ends e).1 = x ∨ (g.ends e).2 = x then 1 else 0 : ℕ) = 2 := by
    intro e he
    rw [← Finset.card_filter]
    have eq : g.vertices.filter (fun x => (g.ends e).1 = x ∨ (g.ends e).2 = x) =
        {(g.ends e).1, (g.ends e).2} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      have := g.inside e he
      grind
    rw [eq]
    simp [distinct g e he]
  rw [Finset.sum_congr rfl each]
  simp [mul_comm]

def candidates (b : Finset V) :=
  (g.vertices \ b).filter fun x => (incident g x).card ≤ 2

theorem small (b : Finset V) (h : ¬ (candidates g b).Nonempty) :
    g.vertices.card ≤ 3 * b.card ∧ g.edges.card ≤ 3 * b.card := by
  have a : 3 * (g.vertices \ b).card ≤ 2 * g.edges.card := by
    rw [← degreeSum, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset
      (Finset.sdiff_subset (s₁ := g.vertices) (s₂ := b)) (f := fun x => (incident g x).card))
    intro x hx
    exact Nat.le_of_not_lt (fun ht => h ⟨x,Finset.mem_filter.mpr ⟨hx,by omega⟩⟩)
  have := Finset.le_card_sdiff b g.vertices
  have := edgeBound g
  omega

def isolate (x : V) (h : ¬ (incident g x).Nonempty) : Tree E V where
  vertices := g.vertices.erase x
  edges := g.edges
  ends := g.ends
  inside e he := by
    have a := g.inside e he
    exact ⟨Finset.mem_erase.mpr ⟨fun eq => h ⟨e,Finset.mem_filter.mpr ⟨he,.inl eq⟩⟩,a.1⟩,
      Finset.mem_erase.mpr ⟨fun eq => h ⟨e,Finset.mem_filter.mpr ⟨he,.inr eq⟩⟩,a.2⟩⟩
  bridge := g.bridge

variable (w : E → W) (b : Finset V)

/-- Largest edge identity among maximum-score incidences. -/
def strongest (x : V) (h : (incident g x).Nonempty) :=
  let a := (incident g x).image w
  let m := a.max' (h.image w)
  let s := (incident g x).filter (fun i => w i = m)
  s.max' (by
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp (a.max'_mem (h.image w))
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,eq⟩⟩)

theorem strongest_spec (x : V) (h : (incident g x).Nonempty) :
    strongest g w x h ∈ incident g x ∧
    ∀ j ∈ incident g x, w j ≤ w (strongest g w x h) ∧
      (w j = w (strongest g w x h) → j ≤ strongest g w x h) := by
  unfold strongest
  dsimp only
  generalize_proofs ha hs
  obtain ⟨hi,eq⟩ := Finset.mem_filter.mp (Finset.max'_mem _ hs)
  refine ⟨hi,fun j hj => ?_⟩
  rw [eq]
  exact ⟨Finset.le_max' _ _ (Finset.mem_image_of_mem w hj),
    fun he => Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hj,he⟩)⟩

/-- A trace stores the removed vertex and the occurrence to reinstate.
The untouched incident occurrence carries the segment minimum. -/
inductive Trace (w : E → W) (b : Finset V) :
    Tree E V → List (V × Option E) → Tree E V → Prop
  | stop {t} (h : ¬ (candidates t b).Nonempty) : Trace w b t [] t
  | alone {t x l r} (hc : (candidates t b).Nonempty) (hx : x = (candidates t b).min' hc)
      (h : ¬ (incident t x).Nonempty) (tail : Trace w b (isolate t x h) l r) :
      Trace w b t ((x,none)::l) r
  | step {t x y i l r} (hc : (candidates t b).Nonempty) (hx : x = (candidates t b).min' hc)
      (h : (incident t x).Nonempty) (pick : i = strongest t w x h)
      (hi : i ∈ t.edges) (ends : t.ends i = (x,y) ∨ t.ends i = (y,x))
      (tail : Trace w b (contract t i hi x y ends) l r) :
      Trace w b t ((x,some i)::l) r

theorem reduce (hb : b ⊆ g.vertices) :
    ∃ l r, Trace w b g l r ∧ b ⊆ r.vertices ∧
      (¬ (candidates r b).Nonempty) ∧ r.vertices.card ≤ 3 * b.card ∧
      r.edges.card ≤ 3 * b.card := by
  by_cases hc : (candidates g b).Nonempty
  · let x := (candidates g b).min' hc
    have hx : x ∈ candidates g b := Finset.min'_mem _ hc
    obtain ⟨hv,hn⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1
    have sub : b ⊆ g.vertices.erase x := by
      intro z hz
      exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hn hz,hb hz⟩
    by_cases h : (incident g x).Nonempty
    · let i := strongest g w x h
      have hi : i ∈ incident g x := (strongest_spec g w x h).1
      obtain ⟨he,inc⟩ := Finset.mem_filter.mp hi
      obtain ⟨y,hy⟩ : ∃ y, g.ends i = (x,y) ∨ g.ends i = (y,x) := by
        rcases inc with a|a
        · exact ⟨(g.ends i).2,.inl (Prod.ext a rfl)⟩
        · exact ⟨(g.ends i).1,.inr (Prod.ext rfl a)⟩
      obtain ⟨l,r,ht,rest⟩ := reduce (contract g i he x y hy) w b sub
      exact ⟨_,r,.step hc rfl h rfl he hy ht,rest⟩
    · obtain ⟨l,r,ht,rest⟩ := reduce (isolate g x h) w b sub
      exact ⟨_,r,.alone hc rfl h ht,rest⟩
  · exact ⟨[],g,.stop hc,hb,hc,small g b hc⟩
termination_by g.vertices.card
decreasing_by all_goals exact Finset.card_erase_lt_of_mem hv

end URMForestLift.Reduction
