import URMCutPack

namespace URMForestLift.Reduction.Cut
open Finset Summary.Bits Numbering
variable {B U I : Type} [LinearOrder U] [LinearOrder I]
    {g r : Tree I U} {A : Finset U} {w : I → Score} {log : List (U × Option I)}

theorem trace_cuts (tr : Trace w A g log r) (p : B → U) (hit : ∀ x, p x ∈ A) :
    cuts (treeNet g w) p = cuts (treeNet r w) p := by
  apply (cuts_eq ..).mpr
  intro t x y
  have h := (Trace.paths g w A tr).2 (fun _ => False) (fun _ d => d.elim)
    t _ (hit x) _ (hit y)
  unfold URMForestLift.Reduction.live at h
  simpa only [reaches,treeNet,not_false_eq_true,true_and] using h

theorem run_cuts {a : I → Prop} (run : On g.ends w a (fun i => i ∈ g.edges))
    (p : B → U) : cuts ⟨g.ends,w,a⟩ p = cuts (treeNet g w) p := by
  apply (cuts_eq ..).mpr
  intro t x y
  constructor
  · intro path
    apply transport id _ path
    intro i hi
    exact transport id (fun j hj => direct j ⟨hj.1,hi.2.trans hj.2⟩) (run.span i hi.1)
  · exact transport id (fun i hi => direct i ⟨run.sub i hi.1,hi.2⟩)

variable {b n k m : ℕ} [Fintype U] (P : Fin m → U × U)
    (W : Fin m → ℕ ×ₗ Bool) (φ : ℚ ↪o ℚ)

theorem run_scaled :
    On P (scaled φ ∘ W) (fun _ => True) (decision P W) := by
  have run := rational_scan P W
  refine ⟨fun _ _ => trivial,run.bridge,fun i _ => ?_⟩
  exact transport id (fun j hj => direct j
    ⟨hj.1,(Piece.move_strict φ).monotone hj.2⟩) (run.span i)

theorem verdict :
    Safe (all P (scaled φ ∘ W)) ↔ ∀ i, (ofLex (W i)).2 = false → decision P W i := by
  refine (safe_iff (all P (scaled φ ∘ W)) (run_scaled P W φ)).trans ?_
  exact ⟨fun h i => h i trivial,fun h i _ => h i⟩

open RowJoin

/-- The actual survivor set is decoded on the same scale as the
input scores. The trace and greedy scan disappear from the signature. -/
theorem scan_shows (s : B → Fin b) (a d : Fin b → Bool) (u : V b n k → ℕ)
    (w : Fin m → ℕ ×ₗ Bool) (p : Fin m → V b n k × V b n k) (old : Finset (V b n k))
    (hit : ∀ x, a (s x) = true) {z} (hz : scanSlots a d u w p old = some z) :
    Shows z.2.2.1 s (fun x => scale φ (u (common s n k x)))
      ((Output.residue (terminals n k a) u w p).image (scale φ))
      (cuts (all p (scaled φ ∘ w)) (common s n k)) := by
  unfold scanSlots Output.runAll Output.emit at hz
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hz
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp hy
  have atSlot (x) : common s n k x ∈ terminals n k a := (terminals_mem _ _).mpr (hit x)
  have slots : (bag b n k).orderEmbOfFin (bag_card b n k) ∘ s = common s n k :=
    funext fun x => bag_index (s x)
  have out := pack_resize (bag b n k) (terminals n k a) old univ (onBag false d)
    u w c φ (bag_card b n k) s (filter_subset _ _) (fun x => by
      rw [bag_index]; exact atSlot x)
  have tr := c.trace.mapScores (scaled φ) ((Piece.move_strict φ).comp rational_strict)
  have eq := (run_cuts (g := scanTree p w (fun i => i ∈ (univ : Finset (Fin m)))
    univ (by intro i _; exact ⟨mem_univ _,mem_univ _⟩))
    (w := scaled φ ∘ w) (a := fun _ => True) (run_scaled p w φ) (common s n k)).trans
      (trace_cuts tr _ atSlot)
  have view : cuts (all p (scaled φ ∘ w)) (common s n k) =
      cuts (treeNet c.tree (scaled φ ∘ w)) (common s n k) := eq
  rw [slots] at out
  simp only [bag_index] at out
  unfold Output.residue
  rw [hc,view]
  exact out

end URMForestLift.Reduction.Cut
#print axioms URMForestLift.Reduction.Cut.trace_cuts
#print axioms URMForestLift.Reduction.Cut.run_cuts
#print axioms URMForestLift.Reduction.Cut.run_scaled
#print axioms URMForestLift.Reduction.Cut.verdict
#print axioms URMForestLift.Reduction.Cut.scan_shows
