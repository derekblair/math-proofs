import MathProofs.DyadicRank.MomentOrbitCount

/-! Use the panel of the degree survey for two tests per raw arc.
The backward test uses the inverse table, never a scan of nonedges. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route Sieve.Pinned
variable {n p : ℕ}

def arcTest (b : Route.Panel n) (N : Input n) (e : Equiv.Perm (Fin n)) :=
  (List.finRange n).all fun x => (N x).all fun y => Route.member (Route.row b (e x)) (e y)

theorem arcTest_iff (N : Input n) (e : Equiv.Perm (Fin n)) :
    arcTest (Discovery.prepare N).1 N e = true ↔ ∀ x y, y ∈ N x → e y ∈ N (e x) := by
  have hs (x y : Fin n) :
      Route.member (Route.row (Discovery.prepare N).1 x) y = true ↔ y ∈ N x :=
    ((Route.panel_spec N (List.finRange n) (List.finRange n) x (List.mem_finRange x)).1.2 y).trans
      (Discovery.mem_keys N x y)
  simp only [arcTest,List.all_eq_true,List.mem_finRange,true_implies,hs]

def orbitTest (b : Route.Panel n) (N : Input n) (w : Rows n p) (e : Equiv.Perm (Fin n)) :=
  (arcTest b N e && arcTest b N e.symm) && decide (∀ j x, w j x = w j (e x))

theorem orbitTest_iff (N : Input n) (w : Rows n p) (e : Equiv.Perm (Fin n)) :
    orbitTest (Discovery.prepare N).1 N w e = true ↔ Preserves N w e := by
  simp only [orbitTest,Bool.and_eq_true,decide_eq_true_eq,arcTest_iff]
  constructor
  · rintro ⟨⟨hf,hb⟩,hw⟩
    refine ⟨fun x y => ⟨hf x y,fun h => ?_⟩,hw⟩
    simpa only [Equiv.symm_apply_apply] using hb (e x) (e y) h
  · intro h
    refine ⟨⟨fun x y => (h.1 x y).mp,fun x y ha => ?_⟩,h.2⟩
    exact (h.1 (e.symm x) (e.symm y)).mpr (by simpa only [Equiv.apply_symm_apply] using ha)

def orbitKey (N : Input n) (w : Rows n p) (e : Equiv.Perm (Fin n)) : Fin n → Fin n :=
  if orbitTest (Discovery.prepare N).1 N w e then leastImage e else id

theorem orbitKey_spec (N : Input n) (w : Rows n p) (e : Equiv.Perm (Fin n)) :
    RepresentsPins N w (orbitKey N w e) := by
  unfold orbitKey
  split
  · rename_i h
    exact represents_least ((orbitTest_iff N w e).mp h)
  · exact ⟨fun _ => rfl,fun _ _ => rfl⟩

end DyadicRank.Cache.Slots.Deferred.Direct
