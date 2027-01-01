import URMCutJoin
import URMEdgeView

namespace URMForestLift.Reduction.Cut
open Summary.Bits Numbering Finset
variable {B I U : Type} (N : Net I U) (p : B → U) (i : I)

theorem single_safe (uniq : ∀ j, N.used j → j = i)
    (ne : (N.pair i).1 ≠ (N.pair i).2) : Safe N := by
  classical
  intro t _ d
  let f := fun x => if x = (N.pair i).1 ∧ N.score i = t then d i else false
  refine ⟨f,?_⟩
  intro j hj _
  rw [uniq j hj]
  by_cases eq : N.score i = t <;> simp [delta,f,flip,ne.symm,eq]

theorem single_cuts (inj : Function.Injective p) (live : N.used i)
    (uniq : ∀ j, N.used j → j = i) (u v : B)
    (ends : Same (p u,p v) (N.pair i)) (t : Score) (c : B → Bool) :
    cuts N p t c ↔ (t ≤ N.score i → c u = c v) := by
  classical
  have link (f : U → Bool) (hc : ∀ x, f (p x) = c x) :
      f (N.pair i).1 = f (N.pair i).2 ↔ c u = c v := by
    rcases ends with eq|eq
    · rw [← eq]
      change f (p u) = f (p v) ↔ _
      rw [hc,hc]
    · have rev : N.pair i = (p v,p u) := by
        exact (congrArg Prod.swap eq).symm
      rw [rev]
      change f (p v) = f (p u) ↔ _
      rw [hc,hc,eq_comm]
  constructor
  · rintro ⟨f,hf,hc⟩ ge
    exact (link f hc).mp ((solid N t f).mp hf i live ge)
  · intro equal
    let f := fun x => decide (∃ a, p a = x ∧ c a = true)
    have hc (a) : f (p a) = c a := by
      apply Bool.eq_iff_iff.mpr
      simp only [f,decide_eq_true_eq,inj.eq_iff,exists_eq_left]
    refine ⟨f,(solid N t f).mpr ?_,hc⟩
    intro j hj
    rw [uniq j hj]
    exact fun ge => (link f hc).mpr (equal ge)

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {t m n : ℕ} {td : URMTreewidth.NiceTD V} {M : Finset (Sym2 V)}
    {f : V → Fin (t+1)} {x : Row (t+1) n m} {u v : V} {ρ : V → ℚ} {φ : ℚ ↪o ℚ}

/-- Adjoining a single edge between terminals is the same gluing
test, with one occurrence on the right. Its selected bit participates
even if the left side already contains a parallel segment. -/
theorem edge_glue (h : (URMTreewidth.NiceTD.introE u v td).SubtreeValid G t)
    (fit : Program.InjectiveOnBag td.bag f) (L : Ready M td f x) (a : Rep M td f x ρ φ)
    (hu : u ∈ Graph.boundary M td) (hv : v ∈ Graph.boundary M td) :
    let take := Graph.flag M s(u,v)
    let P := all (Edge.pairs x (f u) (f v)) (scaled φ ∘ Edge.scores x (f u) (f v) take)
    let T := original M ρ (.introE u v td)
    (Safe P ↔ Safe T) ∧
      cuts P (common (slots M td f) n 0) = cuts T (fun z : ↥(Graph.boundary M td) => z.val) := by
  let e := s(u,v)
  let A := Graph.boundary M td
  let s := slots M td f
  let port := fun z : ↥A => z.val
  let g := Graph.ends (V := V)
  let w := (Graph.data M ρ).weight
  let q : Fin 1 → Vertex (t+1) 0 × Vertex (t+1) 0 := fun _ => (.inl (f u),.inl (f v))
  let R := all q (fun _ => w e)
  let D : Net (Sym2 V) V := ⟨g,w,({e} : Set (Sym2 V))⟩
  have pair : Same (u,v) (g e) := by
    rcases Graph.orientation u v with ⟨a,b⟩|⟨a,b⟩
    · exact .inl (Prod.ext a b)
    · exact .inr (Prod.ext a b)
  have inside : (g e).1 ∈ A ∧ (g e).2 ∈ A := by
    rcases pair with p|p
    · rw [← p]; exact ⟨hu,hv⟩
    · have rev : g e = (v,u) := (congrArg Prod.swap p).symm
      rw [rev]; exact ⟨hv,hu⟩
  have extra : Graph.inputsAt M (.introE u v td) =
      Graph.inputsAt M td ∪ ({e} : Set (Sym2 V)) := by
    simp only [Graph.inputsAt,URMTreewidth.NiceTD.introEdges,coe_insert,Graph.live]
    rw [Piece.activeEdge Graph.ends (↑(URMTreewidth.satVerts M) : Set V)
      (↑td.introEdges : Set (Sym2 V)) s(u,v)
      ⟨(mem_inter.mp inside.1).2,(mem_inter.mp inside.2).2⟩]
    ext z
    simp [e,or_comm]
  have full : Glue (original M ρ td) port D port (original M ρ (.introE u v td)) port id id := by
    unfold original
    rw [extra]
    refine glue_union _ _ _ _ _ Set.univ A ?_ (fun _ _ => ⟨trivial,trivial⟩)
      ?_ (fun _ => trivial) (fun z _ hz => ⟨⟨z,hz⟩,rfl⟩)
    · refine Set.disjoint_left.mpr ?_
      intro z hz he
      have m : z ∈ td.introEdges := hz.1
      rw [Set.mem_singleton_iff.mp he] at m
      exact h.2.2.2.1 m
    · intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact inside
  have small : Glue (rowNet x φ) (side s n) R (side s 0)
      (all (Edge.pairs x (f u) (f v))
        (scaled φ ∘ Edge.scores x (f u) (f v) (Graph.flag M e)))
      (common s n 0) (first 1) (second m) := by
    refine glue_blocks s x.2.2.1 q (scaled φ ∘ segment x) (fun _ => w e) _ _ ?_ ?_ ?_
    · intro i
      constructor
      · simp only [Edge.pairs,Edge.appendOne,first,Equiv.symm_apply_apply] <;> rfl
      · rw [Function.comp_apply,first,Edge.score_old] <;> rfl
    · intro i
      rw [Subsingleton.elim i 0]
      constructor
      · simp only [Edge.pairs,Edge.appendOne,second,Equiv.symm_apply_apply] <;> rfl
      · rw [Function.comp_apply,second,Edge.score_new]
        exact (Graph.edge_pin (M := M) (ρ := ρ) (x := u) (y := v) φ
          (vertexRank x (f u)) (vertexRank x (f v)) (a.ranks _ hu).symm (a.ranks _ hv).symm).symm
    · exact fun _ => ⟨⟨⟨u,hu⟩,rfl⟩,⟨⟨v,hv⟩,rfl⟩⟩
  have ne : f u ≠ f v := fun eq => G.ne_of_adj h.1 (fit u h.2.1 v h.2.2.1 eq)
  have nj : (g e).1 ≠ (g e).2 := by
    intro eq
    apply G.ne_of_adj h.1
    rcases Graph.orientation u v with ⟨a,b⟩|⟨a,b⟩
    · exact a.trans (eq.trans b.symm)
    · exact a.trans (eq.symm.trans b.symm)
  have oi : ∀ i, R.used i → i = 0 := fun _ _ => Subsingleton.elim _ _
  have od : ∀ i, D.used i → i = e := fun _ hi => hi
  refine substitute small full (forest_safe _ L.clean.forest)
    (single_safe R 0 oi (fun eq => ne (Sum.inl.inj eq))) a.safe (single_safe D e od nj) a.view ?_
  have inj : Function.Injective (side s 0) := fun i j eq =>
    Subtype.ext (fit _ (mem_inter.mp i.property).1 _ (mem_inter.mp j.property).1 (Sum.inl.inj eq))
  funext t c
  exact propext ((single_cuts R _ 0 inj trivial oi ⟨u,hu⟩ ⟨v,hv⟩ (.inl rfl) t c).trans
    (single_cuts D port e Subtype.val_injective rfl od ⟨u,hu⟩ ⟨v,hv⟩ pair t c).symm)

end URMForestLift.Reduction.Cut
#print axioms URMForestLift.Reduction.Cut.single_safe
#print axioms URMForestLift.Reduction.Cut.single_cuts
#print axioms URMForestLift.Reduction.Cut.edge_glue
