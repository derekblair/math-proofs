import MathProofs.Kirkman27.Change

namespace Kirkman27.Rotational

theorem point_slot {i a : Nat} (hi : i < 1640) (ha : a < 3) :
    field 7 (row i) a < 24 ∧ ¬ Hit (mask a (row i)) (field 7 (row i) a) := by
  have v := allBelow_get rows_valid i hi
  simp only [validRow,Bool.and_eq_true] at v
  simpa [Hit] using allBelow_get v.2 a ha

theorem slot_distinct {i a b : Nat} (hi : i < 1640) (ha : a < 3) (hb : b < 3)
    (eq : field 7 (row i) a = field 7 (row i) b) : a = b := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_lt fun lt => (point_slot hi ha).2 (hit_mask.mpr ⟨b,lt,eq.symm⟩)
  · exact Nat.le_of_not_lt fun lt => (point_slot hi hb).2 (hit_mask.mpr ⟨a,lt,eq⟩)

theorem within {x : Nat} (hx : x < 12) : Hit (4095 <<< 24) (24+x) := by
  have e : 4095 = low 12 := by decide
  rw [e]
  unfold Hit
  rw [Nat.testBit_shiftLeft]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),hit_low.mpr (by omega)⟩

theorem mixed {i x y : Nat} (hi : i < 1640) (hm : ¬ i < 320) (hx : x < 12) (hy : y < 12)
    (a : Hit (mask 6 (row i)) (24+x)) (b : Hit (mask 6 (row i)) (24+y)) : x = y := by
  have h := allBelow_get rows_valid i hi
  simp only [validRow,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have u := hit_and.mpr ⟨a,within hx⟩
  have v := hit_and.mpr ⟨b,within hy⟩
  rcases h.1.2.resolve_left hm with e|e <;> rw [e,hit_one] at u v <;> omega

/-- Without a pure triangle the twelve within-layer offsets would
require twelve disjoint triples on just twenty-four points. -/
theorem hasPure {s : Nat} (hs : Cover starters s) : ∃ i, Hit s i ∧ i < 320 := by
  apply Classical.byContradiction
  intro none
  have pick (x : Nat) (hx : x < 12) := hs.total (24+x) (by change 24+x < 48; omega)
  let f (x : Nat) := if h : x < 12 then Classical.choose (pick x h) else 0
  have spec (x : Nat) (hx : x < 12) : Hit s (f x) ∧ f x < 1640 ∧
      Hit (mask 6 (row (f x))) (24+x) := by
    have h := Classical.choose_spec (pick x hx)
    simpa [f,hx] using And.intro h.1 (hit_col.mp h.2)
  let g (a : Nat) := field 7 (row (f (a/3))) (a%3)
  have v (a : Nat) (ha : a < 36) : g a < 24 :=
    (point_slot (spec (a/3) (by omega)).2.1 (Nat.mod_lt a (by decide))).1
  have inj (a b : Nat) (ha : a < 36) (hb : b < 36) (eq : g a = g b) : a = b := by
    obtain ⟨sa,va,pa⟩ := spec (a/3) (by omega)
    obtain ⟨sb,vb,pb⟩ := spec (b/3) (by omega)
    have same : f (a/3) = f (b/3) := by
      apply Classical.byContradiction
      intro e
      exact hs.apart _ sa _ sb e (hit_clash.mpr ⟨g b,
        hit_mask.mpr ⟨a%3,by omega,eq⟩, vb,hit_mask.mpr ⟨b%3,by omega,rfl⟩⟩)
    rw [← same] at pb
    have q := mixed va (fun e => none ⟨_,sa,e⟩) (by omega) (by omega) pa pb
    unfold g at eq
    rw [← same] at eq
    have r := slot_distinct va (by omega) (by omega) eq
    omega
  have nd : ((List.range 36).map g).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp_of_mem
      (fun a b ne h => ne (inj _ _ (List.mem_range.mp a) (List.mem_range.mp b) h))
      List.nodup_range
  have sub : (List.range 36).map g ⊆ List.range 24 := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (v _ (List.mem_range.mp ha))
  have bad := nd.length_le_of_subset sub
  simp at bad

end Kirkman27.Rotational
