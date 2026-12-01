import Mathproofs.Combinatorics.EGDoubleRoot

namespace EGThreeDefects
open SimpleGraph

universe u
variable {V : Type u} {L A B : SimpleGraph V} {r : V}

private theorem leftEdgesUntilRoot
    (hcover : ∀ ⦃x y : V⦄, L.Adj x y → A.Adj x y ∨ B.Adj x y)
    (hsep : ∀ ⦃x : V⦄, x ∈ A.support → x ∈ B.support → x = r)
    {x y : V} (p : L.Walk x y) :
    x ∈ A.support → r ∉ p.support.dropLast → ∀ e ∈ p.edges, e ∈ A.edgeSet := by
  induction p with
  | nil => simp
  | @cons x y z h q ih =>
    intro hx hr e he
    have hr' : r ∉ x :: q.support.dropLast := by
      simpa only [Walk.support_cons, List.dropLast_cons_of_ne_nil q.support_ne_nil] using hr
    have ha : A.Adj x y := by
      rcases hcover h with ha | hb
      · exact ha
      · have hxr := hsep hx hb.mem_support_left
        exact (hr' (List.mem_cons.mpr (Or.inl hxr.symm))).elim
    rw [Walk.edges_cons] at he
    rcases List.mem_cons.mp he with he | he
    · subst e
      exact (SimpleGraph.mem_edgeSet A).mpr ha
    · exact ih ha.mem_support_right (fun hm => hr' (List.mem_cons.mpr (Or.inr hm))) e he

private theorem pathEnd_not_mem_dropLast
    {x y : V} (p : L.Walk x y) (hxy : x ≠ y) (hp : p.IsPath) :
    y ∉ p.support.dropLast := by
  have hn : ¬ p.Nil := Walk.not_nil_of_ne hxy
  have hc : p.support.dropLast ++ [y] = p.support := by
    simpa only [p.support_dropLast hn] using p.support_dropLast_concat hn
  have hnd : (p.support.dropLast ++ [y]).Nodup := hc.symm ▸ hp.support_nodup
  rw [List.nodup_append'] at hnd
  exact fun hm => hnd.2.2 hm (by simp)

/-- An actual simple path between exclusive nonroot vertices of opposite summands yields
the two root-to-terminal routes, oriented inward, whose lengths add to the original length. -/
theorem path_across_one_sum [DecidableEq V] (A B : SimpleGraph V) (r : V)
    (hsep : ∀ ⦃x : V⦄, x ∈ A.support → x ∈ B.support → x = r)
    {x y : V} (hx : x ∈ A.support) (hy : y ∈ B.support)
    (hxB : x ∉ B.support) (hyA : y ∉ A.support) (hxr : x ≠ r) (hyr : y ≠ r)
    (p : (A ⊔ B).Walk x y) (hp : p.IsPath) :
    ∃ q : A.Walk x r, ∃ s : B.Walk y r,
      q.IsPath ∧ s.IsPath ∧ q.length + s.length = p.length := by
  have hcover : ∀ ⦃a b : V⦄, (A ⊔ B).Adj a b → A.Adj a b ∨ B.Adj a b := by
    intro a b h
    exact h
  have hcover' : ∀ ⦃a b : V⦄, (A ⊔ B).Adj a b → B.Adj a b ∨ A.Adj a b := by
    intro a b h
    exact (hcover h).symm
  have hsep' : ∀ ⦃v : V⦄, v ∈ B.support → v ∈ A.support → v = r := by
    intro v hB hA
    exact hsep hA hB
  have hxy : x ≠ y := fun he => hxB (he.symm ▸ hy)
  have hr : r ∈ p.support := by
    by_contra hr
    have hn : ¬ p.Nil := Walk.not_nil_of_ne hxy
    have hc : p.support.dropLast ++ [y] = p.support := by
      simpa only [p.support_dropLast hn] using p.support_dropLast_concat hn
    have hr' : r ∉ p.support.dropLast := by
      intro hm
      exact hr (hc ▸ List.mem_append.mpr (Or.inl hm))
    let q := p.transfer A (leftEdgesUntilRoot hcover hsep p hx hr')
    have hqn : ¬ q.reverse.Nil := Walk.not_nil_of_ne hxy.symm
    exact hyA (q.reverse.adj_snd hqn).mem_support_left
  let q := p.takeUntil r hr
  let s := p.dropUntil r hr
  have hq : q.IsPath := hp.takeUntil hr
  have hs : s.IsPath := hp.dropUntil hr
  have hqA := leftEdgesUntilRoot hcover hsep q hx (pathEnd_not_mem_dropLast q hxr hq)
  have hsB := leftEdgesUntilRoot hcover' hsep' s.reverse hy
    (pathEnd_not_mem_dropLast s.reverse hyr hs.reverse)
  refine ⟨q.transfer A hqA, s.reverse.transfer B hsB, hq.transfer hqA, hs.reverse.transfer hsB, ?_⟩
  calc
    (q.transfer A hqA).length + (s.reverse.transfer B hsB).length = q.length + s.length := by
      rw [q.length_transfer hqA, s.reverse.length_transfer hsB, Walk.length_reverse]
    _ = (q.append s).length := (Walk.length_append q s).symm
    _ = p.length := congrArg (fun w : (A ⊔ B).Walk x y => w.length) (p.take_spec hr)

section Double
variable [DecidableEq V]

private def doublesPathProjectHom (G : SimpleGraph V) (r : V) (s : Bool) :
    G.map (doubleCopy r s) →g G where
  toFun := doubleProject r
  map_rel' := by
    intro a b hab
    obtain ⟨x, y, hxy, rfl, rfl⟩ := (SimpleGraph.map_adj (doubleCopy r s) G a b).mp hab
    simpa only [doubleProject_copy] using hxy

private theorem support_subset_of_end_path
    {W : Type u} {H : SimpleGraph W} {a b : W} (p : H.Walk a b) :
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

/-- A nonempty actual simple walk in a copy projects to an actual simple walk in G
with identical length. Endpoints are the images by the concrete fold map. -/
theorem simple_path_in_copy_projects (G : SimpleGraph V) (r : V) (t : Bool)
    {a b : DoubleVertex r} (p : (G.map (doubleCopy r t)).Walk a b)
    (hp : p.IsPath) (hn : ¬ p.Nil) :
    ∃ q : G.Walk (doubleProject r a) (doubleProject r b), q.IsPath ∧ q.length = p.length := by
  let f := doublesPathProjectHom G r t
  have hnrev : ¬ p.reverse.Nil := by simpa using hn
  have hs : ∀ z ∈ p.support, z ∈ (G.map (doubleCopy r t)).support :=
    support_subset_of_end_path p (p.reverse.adj_snd hnrev).mem_support_left
  have hinj : ∀ x ∈ p.support, ∀ y ∈ p.support, f x = f y → x = y := by
    intro x hx y hy hxy
    have hx' := hs x hx
    have hy' := hs y hy
    rw [SimpleGraph.support_map] at hx' hy'
    obtain ⟨a', _, rfl⟩ := hx'
    obtain ⟨b', _, rfl⟩ := hy'
    change doubleProject r (doubleCopy r t a') = doubleProject r (doubleCopy r t b') at hxy
    exact congrArg (doubleCopy r t) (show a' = b' by simpa only [doubleProject_copy] using hxy)
  have hmap : (p.map f).IsPath := by
    rw [Walk.isPath_def, Walk.support_map]
    exact List.Nodup.map_on hinj hp.support_nodup
  exact ⟨p.map f, hmap, Walk.length_map f p⟩

/-- The endpoint-to-endpoint path left after removing the added mixed-join edge
is a sum of two actual original terminal path lengths. -/
theorem doubledGraph_cross_path_projects (G : SimpleGraph V) (r : V) {b : V}
    (hbr : b ≠ r) (hb : b ∈ G.support)
    (p : (doubledGraph G r).Walk (doubleCopy r false b) (doubleCopy r true b))
    (hp : p.IsPath) :
    ∃ q s : G.Walk b r, q.IsPath ∧ s.IsPath ∧ q.length + s.length = p.length := by
  have h0 : doubleCopy r false b ∈ (G.map (doubleCopy r false)).support := by
    rw [SimpleGraph.support_map]
    exact ⟨b, hb, rfl⟩
  have h1 : doubleCopy r true b ∈ (G.map (doubleCopy r true)).support := by
    rw [SimpleGraph.support_map]
    exact ⟨b, hb, rfl⟩
  have hne (t : Bool) : doubleCopy r t b ≠ none := by
    intro h
    apply hbr
    calc
      b = doubleProject r (doubleCopy r t b) := (doubleProject_copy r t b).symm
      _ = doubleProject r none := congrArg (doubleProject r) h
      _ = r := rfl
  have hnot0 : doubleCopy r false b ∉ (G.map (doubleCopy r true)).support :=
    fun h => hne false (double_support_inter G r h0 h)
  have hnot1 : doubleCopy r true b ∉ (G.map (doubleCopy r false)).support :=
    fun h => hne true (double_support_inter G r h h1)
  obtain ⟨q, s, hq, hs, hl⟩ := path_across_one_sum (G.map (doubleCopy r false))
    (G.map (doubleCopy r true)) none (double_support_inter G r)
    h0 h1 hnot0 hnot1 (hne false) (hne true) p hp
  obtain ⟨q', hq', hlq⟩ := simple_path_in_copy_projects G r false q hq (Walk.not_nil_of_ne (hne false))
  obtain ⟨s', hs', hls⟩ := simple_path_in_copy_projects G r true s hs (Walk.not_nil_of_ne (hne true))
  let q'' := q'.copy (doubleProject_copy r false b) rfl
  let s'' := s'.copy (doubleProject_copy r true b) rfl
  refine ⟨q'', s'', ?_, ?_, ?_⟩
  · exact (Walk.isPath_copy q' (doubleProject_copy r false b) rfl).mpr hq'
  · exact (Walk.isPath_copy s' (doubleProject_copy r true b) rfl).mpr hs'
  · change q''.length + s''.length = p.length
    have hlenQ : q''.length = q'.length :=
      Walk.length_copy q' (doubleProject_copy r false b) rfl
    have hlenS : s''.length = s'.length :=
      Walk.length_copy s' (doubleProject_copy r true b) rfl
    exact (congrArg₂ (· + ·) (hlenQ.trans hlq) (hlenS.trans hls)).trans hl

end Double

#print axioms EGThreeDefects.path_across_one_sum
#print axioms EGThreeDefects.simple_path_in_copy_projects
#print axioms EGThreeDefects.doubledGraph_cross_path_projects

end EGThreeDefects
