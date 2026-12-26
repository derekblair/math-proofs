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

omit [LinearOrder E] [LinearOrder V] in
theorem distinct (i : E) (hi : i ∈ g.edges) : (g.ends i).1 ≠ (g.ends i).2 := by
  intro h
  apply g.bridge i hi
  rw [h]

def squash (x y z : V) := if z = x then y else z

omit [LinearOrder E] in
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

theorem edgeBound (g : Tree E V) : g.edges.card ≤ g.vertices.card := by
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
      (Finset.sdiff_subset (s := g.vertices) (t := b)) (f := fun x => (incident g x).card))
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

/-- Retain the reduction data at runtime. The trace and size proofs erase. -/
structure Compression (w : E → W) (b : Finset V) (g : Tree E V) where
  log : List (V × Option E)
  tree : Tree E V
  trace : Trace w b g log tree
  bag : b ⊆ tree.vertices
  done : ¬ (candidates tree b).Nonempty
  bounds : tree.vertices.card ≤ 3 * b.card ∧ tree.edges.card ≤ 3 * b.card

def compress (w : E → W) (b : Finset V) (g : Tree E V) (hb : b ⊆ g.vertices) : Compression w b g := by
  if hc : (candidates g b).Nonempty then
    let x := (candidates g b).min' hc
    have hx : x ∈ candidates g b := Finset.min'_mem _ hc
    have pair := Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1
    have hv := pair.1
    have hn := pair.2
    have sub : b ⊆ g.vertices.erase x := by
      intro z hz
      exact Finset.mem_erase.mpr ⟨by rintro rfl; exact hn hz,hb hz⟩
    if h : (incident g x).Nonempty then
      let i := strongest g w x h
      have hi : i ∈ incident g x := (strongest_spec g w x h).1
      have he := (Finset.mem_filter.mp hi).1
      have inc := (Finset.mem_filter.mp hi).2
      let y := if (g.ends i).1 = x then (g.ends i).2 else (g.ends i).1
      have hy : g.ends i = (x,y) ∨ g.ends i = (y,x) := by
        unfold y
        split
        · exact .inl (Prod.ext (by assumption) rfl)
        · exact .inr (Prod.ext rfl (inc.resolve_left (by assumption)))
      let next := compress w b (contract g i he x y hy) sub
      exact ⟨(x,some i)::next.log,next.tree,.step hc rfl h rfl he hy next.trace,
        next.bag,next.done,next.bounds⟩
    else
      let next := compress w b (isolate g x h) sub
      exact ⟨(x,none)::next.log,next.tree,.alone hc rfl h next.trace,
        next.bag,next.done,next.bounds⟩
  else
    exact ⟨[],g,.stop hc,hb,hc,small g b hc⟩
termination_by g.vertices.card
decreasing_by all_goals exact Finset.card_erase_lt_of_mem hv

theorem reduce (g : Tree E V) (hb : b ⊆ g.vertices) :
    ∃ l r, Trace w b g l r ∧ b ⊆ r.vertices ∧
      (¬ (candidates r b).Nonempty) ∧ r.vertices.card ≤ 3 * b.card ∧
      r.edges.card ≤ 3 * b.card := by
  let c := compress w b g hb
  exact ⟨c.log,c.tree,c.trace,c.bag,c.done,c.bounds⟩

/-- Reopen only occurrences still present in the summary. -/
def live (drop : E → Prop) (t : W) (e : E) :=
  e ∈ g.edges ∧ ¬ drop e ∧ t ≤ w e

theorem contractPath {i : E} (hi : i ∈ g.edges) {x y : V}
    (h : g.ends i = (x,y) ∨ g.ends i = (y,x))
    (best : ∀ j ∈ incident g x, w j ≤ w i)
    (drop : E → Prop) (keep : ¬ drop i) (t : W)
    {u v : V} (hu : u ≠ x) (hv : v ≠ x) :
    Path g.ends (live g w drop t) u v ↔
    Path (contract g i hi x y h).ends (live (contract g i hi x y h) w drop t) u v := by
  let r := contract g i hi x y h
  have fixu : squash x y u = u := if_neg hu
  have fixv : squash x y v = v := if_neg hv
  constructor
  · intro path
    have map : ∀ j, live g w drop t j → Path r.ends (live r w drop t)
        (squash x y (g.ends j).1) (squash x y (g.ends j).2) := by
      intro j hj
      by_cases eq : j = i
      · subst j
        have eq : squash x y (g.ends i).1 = squash x y (g.ends i).2 := by
          rcases h with a|a <;> simp [a,squash]
        rw [eq]
      · exact direct (p := r.ends) (s := live r w drop t) j
          ⟨Finset.mem_erase.mpr ⟨eq,hj.1⟩,hj.2⟩
    simpa only [fixu,fixv] using transport (squash x y) map path
  · intro path
    apply transport id _ path
    intro j hj
    have hj' := (Finset.mem_erase.mp hj.1).2
    have d := direct (p := g.ends) (s := live g w drop t) j ⟨hj',hj.2⟩
    change Path _ _ (squash x y (g.ends j).1) (squash x y (g.ends j).2)
    by_cases inc : (g.ends j).1 = x ∨ (g.ends j).2 = x
    · have a := pull g i x y h (live g w drop t)
        ⟨hi,keep,hj.2.2.trans (best j (Finset.mem_filter.mpr ⟨hj',inc⟩))⟩
      exact (reversePath (a _)).trans (d.trans (a _))
    · have inc := not_or.mp inc
      simp only [squash,if_neg inc.1,if_neg inc.2]
      exact d

theorem Trace.paths {l r} (tr : Trace w b g l r) :
    r.edges ⊆ g.edges ∧ ∀ drop : E → Prop, (∀ i, drop i → i ∈ r.edges) →
    ∀ t u, u ∈ b → ∀ v ∈ b, Path g.ends (live g w drop t) u v ↔
      Path r.ends (live r w drop t) u v := by
  induction tr with
  | stop => exact ⟨Finset.Subset.refl _,fun _ _ _ _ _ _ _ => Iff.rfl⟩
  | alone _ _ _ _ ih => exact ih
  | @step a x y i l r hc hx h pick hi ends _ ih =>
    have sub : r.edges ⊆ a.edges.erase i := ih.1
    refine ⟨sub.trans (Finset.erase_subset _ _),?_⟩
    intro drop hd t u hu v hv
    have hn := (Finset.mem_sdiff.mp (Finset.mem_filter.mp
      (show x ∈ candidates a b from hx.symm ▸ Finset.min'_mem _ hc)).1).2
    have best : ∀ j ∈ incident a x, w j ≤ w i := by
      intro j hj
      rw [pick]
      exact ((strongest_spec a w x h).2 j hj).1
    exact (contractPath a w hi ends best drop
      (fun d => (Finset.mem_erase.mp (sub (hd i d))).1 rfl) t
      (show u ≠ x by grind) (show v ≠ x by grind)).trans (ih.2 drop hd t u hu v hv)
end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.distinct
#print axioms URMForestLift.Reduction.pull
#print axioms URMForestLift.Reduction.edgeBound
#print axioms URMForestLift.Reduction.degreeSum
#print axioms URMForestLift.Reduction.small
#print axioms URMForestLift.Reduction.strongest_spec
#print axioms URMForestLift.Reduction.reduce
#print axioms URMForestLift.Reduction.contractPath
#print axioms URMForestLift.Reduction.Trace.paths
