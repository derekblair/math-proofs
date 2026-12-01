import Mathproofs.Combinatorics.EGOneSum

namespace EGThreeDefects
open SimpleGraph

universe u
variable {V : Type u} [DecidableEq V]

/-- Two tagged copies of the nonroot vertices and a single untagged root. -/
abbrev DoubleVertex (r : V) := Option (Bool × {v : V // v ≠ r})

def doubleProject (r : V) : DoubleVertex r → V
  | none => r
  | some (_, v) => v.val

private def doubleCopyFn (r : V) (s : Bool) (v : V) : DoubleVertex r :=
  if h : v = r then none else some (s, ⟨v, h⟩)

private theorem project_copyFn (r : V) (s : Bool) (v : V) :
    doubleProject r (doubleCopyFn r s v) = v := by
  by_cases hv : v = r <;> simp [doubleProject, doubleCopyFn, hv]

def doubleCopy (r : V) (s : Bool) : V ↪ DoubleVertex r where
  toFun := doubleCopyFn r s
  inj' := (show Function.LeftInverse (doubleProject r) (doubleCopyFn r s) from
    project_copyFn r s).injective

@[simp] theorem doubleProject_copy (r : V) (s : Bool) (v : V) :
    doubleProject r (doubleCopy r s v) = v :=
  project_copyFn r s v

@[simp] theorem copy_root (r : V) (s : Bool) : doubleCopy r s r = none := by
  simp [doubleCopy, doubleCopyFn]

private theorem eq_root_of_cross_copy (r : V) {s t : Bool} (hst : s ≠ t)
    {x y : V} (h : doubleCopy r s x = doubleCopy r t y) : x = r := by
  have hxy : x = y := by simpa only [doubleProject_copy] using congrArg (doubleProject r) h
  subst y
  by_contra hxr
  exact hst (by simpa [doubleCopy, doubleCopyFn, hxr] using h)

def doubledGraph (G : SimpleGraph V) (r : V) : SimpleGraph (DoubleVertex r) :=
  G.map (doubleCopy r false) ⊔ G.map (doubleCopy r true)

theorem double_support_inter (G : SimpleGraph V) (r : V) :
    ∀ ⦃w : DoubleVertex r⦄, w ∈ (G.map (doubleCopy r false)).support →
      w ∈ (G.map (doubleCopy r true)).support → w = none := by
  intro w h0 h1
  rw [SimpleGraph.support_map] at h0 h1
  obtain ⟨x, _, hx⟩ := h0
  obtain ⟨y, _, hy⟩ := h1
  have hxr := eq_root_of_cross_copy r (s := false) (t := true) (by decide) (hx.trans hy.symm)
  simpa [hxr] using hx.symm

private def copyProjectHom (G : SimpleGraph V) (r : V) (s : Bool) :
    G.map (doubleCopy r s) →g G where
  toFun := doubleProject r
  map_rel' := by
    intro a b hab
    obtain ⟨x, y, hxy, rfl, rfl⟩ := (SimpleGraph.map_adj (doubleCopy r s) G a b).mp hab
    simpa only [doubleProject_copy] using hxy

private theorem support_subset_of_end {W : Type u} {H : SimpleGraph W}
    {a b : W} (p : H.Walk a b) :
    b ∈ H.support → ∀ w ∈ p.support, w ∈ H.support := by
  induction p with
  | nil => simp
  | cons e q ih =>
    intro hb w hw
    rw [Walk.support_cons] at hw
    rcases List.mem_cons.mp hw with h | h
    · subst w
      exact e.mem_support_left
    · exact ih hb w h

private theorem cycle_in_copy_projects (G : SimpleGraph V) (r : V) (s : Bool)
    {w : DoubleVertex r} (p : (G.map (doubleCopy r s)).Walk w w) (hp : p.IsCycle) :
    ∃ q : G.Walk (doubleProject r w) (doubleProject r w), q.IsCycle ∧ q.length = p.length := by
  let f := copyProjectHom G r s
  have hs : ∀ z ∈ p.support, z ∈ (G.map (doubleCopy r s)).support :=
    support_subset_of_end p (p.adj_snd hp.not_nil).mem_support_left
  have hinj : ∀ x ∈ p.support.tail, ∀ y ∈ p.support.tail, f x = f y → x = y := by
    intro x hx y hy hxy
    have hx' := hs x (List.mem_of_mem_tail hx)
    have hy' := hs y (List.mem_of_mem_tail hy)
    rw [SimpleGraph.support_map] at hx' hy'
    obtain ⟨a, _, rfl⟩ := hx'
    obtain ⟨b, _, rfl⟩ := hy'
    change doubleProject r (doubleCopy r s a) = doubleProject r (doubleCopy r s b) at hxy
    simpa only [doubleProject_copy] using congrArg (doubleCopy r s)
      (show a = b by simpa only [doubleProject_copy] using hxy)
  have hn : ¬ (p.map f).Nil := by simpa using hp.not_nil
  have hpath : (p.map f).tail.IsPath := by
    rw [Walk.isPath_def, (p.map f).support_tail_of_not_nil hn, Walk.support_map, ← List.map_tail]
    exact List.Nodup.map_on hinj hp.support_nodup
  have hlen : (p.map f).length = p.length := Walk.length_map f p
  have hthree : 3 ≤ (p.map f).length := by rw [hlen]; exact hp.three_le_length
  exact ⟨p.map f, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hpath, hthree⟩, hlen⟩

/-- Every actual simple cycle of the doubled graph projects at unchanged length. -/
theorem doubledGraph_cycle_projects (G : SimpleGraph V) (r : V)
    {w : DoubleVertex r} (p : (doubledGraph G r).Walk w w) (hp : p.IsCycle) :
    ∃ q : G.Walk (doubleProject r w) (doubleProject r w), q.IsCycle ∧ q.length = p.length := by
  rcases cycle_of_one_sum (G.map (doubleCopy r false)) (G.map (doubleCopy r true))
      none (double_support_inter G r) p hp with ⟨q, hq, hl⟩ | ⟨q, hq, hl⟩
  · obtain ⟨q', hq', hl'⟩ := cycle_in_copy_projects G r false q hq
    exact ⟨q', hq', hl'.trans hl⟩
  · obtain ⟨q', hq', hl'⟩ := cycle_in_copy_projects G r true q hq
    exact ⟨q', hq', hl'.trans hl⟩

theorem card_doubleVertex [Fintype V] (r : V) :
    Fintype.card (DoubleVertex r) = 2 * Fintype.card V - 1 := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have heq : Fintype.card {v : V // v = r} = 1 := by
    letI : Unique {v : V // v = r} := { default := ⟨r, rfl⟩, uniq := fun a => Subtype.ext a.property }
    exact Fintype.card_unique
  change Fintype.card (Option (Bool × {v : V // v ≠ r})) = 2 * Fintype.card V - 1
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_subtype_compl (fun v : V => v = r), heq]
  omega

/-- Degrees as finite neighbor-set cardinalities, avoiding decidability choices for adjacency. -/
noncomputable def ndegree {W : Type u} (G : SimpleGraph W) (v : W) : ℕ := (G.neighborSet v).ncard

theorem doubledGraph_root_degree [Finite V] (G : SimpleGraph V) (r : V) :
    ndegree (doubledGraph G r) none = 2 * ndegree G r := by
  have hn (s : Bool) : (G.map (doubleCopy r s)).neighborSet none =
      doubleCopy r s '' G.neighborSet r := by
    simpa only [copy_root] using G.neighborSet_map (doubleCopy r s) r
  have hd : Disjoint (doubleCopy r false '' G.neighborSet r)
      (doubleCopy r true '' G.neighborSet r) := by
    apply Set.disjoint_left.mpr
    intro w h0 h1
    obtain ⟨x, hx, h0⟩ := h0
    obtain ⟨y, _, h1⟩ := h1
    exact (show G.Adj r x from hx).ne
      (eq_root_of_cross_copy r (s := false) (t := true) (by decide) (h0.trans h1.symm)).symm
  change (((G.map (doubleCopy r false)).neighborSet none) ∪
    ((G.map (doubleCopy r true)).neighborSet none)).ncard = 2 * ndegree G r
  rw [hn false, hn true, Set.ncard_union_eq hd, Set.ncard_map, Set.ncard_map, ndegree]
  omega

theorem doubledGraph_other_degree (G : SimpleGraph V) (r : V) (s : Bool) {v : V}
    (hv : v ≠ r) :
    ndegree (doubledGraph G r) (doubleCopy r s v) = ndegree G v := by
  have hnot : ¬ (doubleCopy r s v ∈ (G.map (doubleCopy r (!s))).support) := by
    rw [SimpleGraph.support_map]
    rintro ⟨w, _, hw⟩
    apply hv
    exact eq_root_of_cross_copy r (s := s) (t := !s) (by cases s <;> decide) hw.symm
  have hs : doubledGraph G r = G.map (doubleCopy r s) ⊔ G.map (doubleCopy r (!s)) := by
    cases s <;> simp [doubledGraph, sup_comm]
  have hneigh : (doubledGraph G r).neighborSet (doubleCopy r s v) =
      (G.map (doubleCopy r s)).neighborSet (doubleCopy r s v) := by
    rw [hs]
    ext w
    change (_ ∨ _) ↔ _
    exact ⟨fun h => h.elim id (fun h' => (hnot h'.mem_support_left).elim), Or.inl⟩
  simp only [ndegree, hneigh, SimpleGraph.neighborSet_map, Set.ncard_map]

/-- A degree-two root is repaired without new dyadic cycles. -/
theorem one_defect_repair [Fintype V] (G : SimpleGraph V) (r : V)
    (hr : ndegree G r = 2) (hrest : ∀ v : V, v ≠ r → 3 ≤ ndegree G v)
    (hG : ∀ v : V, ∀ p : G.Walk v v, p.IsCycle → ∀ k : ℕ, 0 < k → p.length ≠ 2^k) :
    (∀ w : DoubleVertex r, 3 ≤ ndegree (doubledGraph G r) w) ∧
    (∀ w : DoubleVertex r, ∀ p : (doubledGraph G r).Walk w w, p.IsCycle →
      ∀ k : ℕ, 0 < k → p.length ≠ 2^k) := by
  constructor
  · intro w
    cases w with
    | none => rw [doubledGraph_root_degree, hr]; decide
    | some sv =>
      obtain ⟨s, v, hv⟩ := sv
      rw [show some (s, ⟨v, hv⟩) = doubleCopy r s v by simp [doubleCopy, doubleCopyFn, hv],
        doubledGraph_other_degree G r s hv]
      exact hrest v hv
  · intro w p hp k hk hn
    obtain ⟨q, hq, hl⟩ := doubledGraph_cycle_projects G r p hp
    exact hG _ q hq k hk (hl.trans hn)

#print axioms EGThreeDefects.double_support_inter
#print axioms EGThreeDefects.doubledGraph_cycle_projects
#print axioms EGThreeDefects.card_doubleVertex
#print axioms EGThreeDefects.doubledGraph_root_degree
#print axioms EGThreeDefects.doubledGraph_other_degree
#print axioms EGThreeDefects.one_defect_repair

theorem doubleVertex_eq_root_or_copy (r : V) (w : DoubleVertex r) :
    w = none ∨ ∃ (s : Bool) (v : V), v ≠ r ∧ w = doubleCopy r s v := by
  cases w with
  | none => exact Or.inl rfl
  | some sv =>
    obtain ⟨s, v, hv⟩ := sv
    exact Or.inr ⟨s, v, hv, by simp [doubleCopy, doubleCopyFn, hv]⟩

end EGThreeDefects
