import MathProofs.PolyspacePoset.OrderTests

/-! Gates and factors as tests on the positions of actual labels. -/
namespace PolyspacePoset.Volume
open Finset
variable {α : Type} [DecidableEq α] {v w ys : List α} {t : Form α}

def separates (v : List α) (g : Gate α) : Bool :=
  decide (∀ x ∈ g.L, ∀ y ∈ g.U, v.idxOf x < v.idxOf y)

theorem gate_position (o : Ordered v w) (h : Supported w.toFinset t) :
    (enabled t && passes t ∅ w) = true ↔ t.factors.all nonzero = true ∧
      ∀ g ∈ t.tests, separates v g = g.want := by
  simp only [enabled,Bool.and_eq_true,List.all_eq_true,passes_iff,empty_union]
  have miss (g : Gate α) (hu : g.U = ∅) : separates v g = true := by simp [separates,hu]
  have gate (g) (hg : g ∈ t.tests) (u : List α) z r (e : w = u ++ z :: r)
      (hz : z ∈ g.U) (d : Disjoint g.U u.toFinset) :
      separates v g = decide (g.L ⊆ u.toFinset) := by
    subst w
    have eq : (∀ x ∈ g.L, ∀ y ∈ g.U, v.idxOf x < v.idxOf y) ↔ g.L ⊆ u.toFinset := by
      have m := h.gates g hg
      refine ⟨fun k x hx => List.mem_toFinset.mpr ((preceding o
        (List.mem_toFinset.mp (m.2 hx))).mpr (k x hx z hz)),?_⟩
      intro s x hx y hy
      have k := (preceding o (List.mem_toFinset.mp (m.1 hy))).not.mp
        (fun b => disjoint_left.mp d hy (List.mem_toFinset.mpr b))
      exact ((preceding o (List.mem_toFinset.mp (m.2 hx))).mp
        (List.mem_toFinset.mp (s hx))).trans_le (le_of_not_gt k)
    simp only [separates,eq]
  constructor
  · rintro ⟨⟨nz,a⟩,b⟩
    refine ⟨nz,?_⟩
    intro g hg
    by_cases k : g.U = ∅
    · have e := a g hg
      simp [defaultTest,k] at e
      simp [miss g k,e]
    have nd : ¬ Disjoint g.U w.toFinset := by
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr k
      exact fun d => disjoint_left.mp d hx ((h.gates g hg).1 hx)
    obtain ⟨u,z,r,e,hz,d⟩ := first_in nd
    simpa [firstTest,hz,d,gate g hg u z r e hz d] using b u z r e g hg
  · rintro ⟨nz,k⟩
    refine ⟨⟨nz,?_⟩,?_⟩
    · intro g hg
      unfold defaultTest
      split
      next hu => simpa [miss g hu] using (k g hg).symm
      · rfl
    · intro u z r e g hg
      unfold firstTest
      split
      next ht => simpa [gate g hg u z r e ht.1 ht.2] using k g hg
      · rfl

def meets (v : List α) (ps : List (α × Endpoint α)) :=
  ∀ p ∈ ps, below v p.1 p.2

theorem position_tests (o : Ordered v w) (h : Supported w.toFinset t)
    (d : Disjoint w.toFinset ys.toFinset) (l : ys.length = t.factors.length) :
    (t.factors.all nonzero = true ∧ race (active (ys.zip t.factors)) v ∅ w) ↔
      meets v (ys.zip t.factors) := by
  let ps := ys.zip t.factors
  have f : ps.map Prod.fst = ys := by simp [ps,List.map_fst_zip,← l]
  have g : ps.map Prod.snd = t.factors := by simp [ps,List.map_snd_zip,l]
  have ep (p : α × Endpoint α) (hp : p ∈ ps) : p.2 ∈ t.factors :=
    g ▸ List.mem_map_of_mem hp
  have other (a : α) (e : Endpoint α) (m : (a,e) ∈ ps) (z : α) (hz : z ∈ w) : a ≠ z := by
    rintro rfl
    have am : a ∈ ps.map Prod.fst := List.mem_map.mpr ⟨_,m,rfl⟩
    rw [f] at am
    exact disjoint_left.mp d (List.mem_toFinset.mpr hz) (List.mem_toFinset.mpr am)
  constructor
  · rintro ⟨nz,b⟩ ⟨a,e⟩ m
    have k := ep _ m
    refine (below_iff (h.endpoints e k)).mpr ⟨List.all_eq_true.mp nz _ k,?_⟩
    intro z hz test
    have ne := other _ _ m z (List.mem_toFinset.mp hz)
    obtain ⟨u,r,eq⟩ := List.append_of_mem (List.mem_toFinset.mp hz)
    have a' := (race_iff ..).mp b u z r eq
    subst w
    rw [empty_union,through o] at a'
    exact a' _ (mem_union_right _ (due_iff.mpr ⟨e,m,test⟩)) ne
  · intro m
    have good (p) (hp : p ∈ ps) := (below_iff (v := v) (a := p.1)
      (h.endpoints p.2 (ep p hp))).mp (m p hp)
    constructor
    · apply List.all_eq_true.mpr
      intro e he
      rw [← g] at he
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
      exact (good p hp).1
    apply (race_iff ..).mpr
    rintro u z r rfl a ha ne
    rw [empty_union] at ha
    rcases mem_union.mp ha with ha|ha
    · have ma := List.mem_toFinset.mp ((mem_insert.mp ha).resolve_left ne)
      exact (preceding o (List.mem_append_left _ ma)).mp ma
    · obtain ⟨e,k,test⟩ := due_iff.mp ha
      rw [through o] at test
      exact (good _ k).2 _ (by simp) test

end PolyspacePoset.Volume
