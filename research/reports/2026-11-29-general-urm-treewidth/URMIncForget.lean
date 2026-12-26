import URMIncForgetSlots

namespace URMForestLift.Reduction.Incidence
open Finset Numbering
variable {E U V : Type} [LinearOrder E] [LinearOrder V] [LinearOrder U] [Fintype U]
    {g r : Tree E V} {b c : Finset V} {w : E → Cut.Score} {l : List (V × Option E)}
    {m : ℕ} {P : Fin m → U × U} {S : Fin m → ℕ ×ₗ Bool} {φ : ℚ ↪o ℚ}

/-- Restrict the terminals of a previous reduction. The scan of its
renamed forest keeps every occurrence. Every vertex eliminated by the
old trace is still private for the smaller set of terminal labels. -/
theorem lift_restrict (tr : Trace w b g l r) (sub : c ⊆ b)
    (view : Presentation P S r.ends w ↑r.edges) (scores : Aligned view φ)
    (forest : Acyclic P (fun _ => True)) :
    Lifted view φ c g.ends (fun i => i ∈ g.edges) := by
  have keep (i : Fin m) : decision P S i := by
    by_contra miss
    apply forest i trivial
    have run := accepted_on P S (fun e => e ∈ (univ : Finset (Fin m)))
    apply transport id _ (run.span i (mem_univ _))
    intro e he
    exact direct e ⟨trivial,by rintro rfl; exact miss he.1⟩
  have seen (i) : (view.name i).val ∈ r.edges := (view.name i).property
  refine ⟨fun i => iff_of_true ((Trace.paths _ _ _ tr).1 (seen i)) (keep i),?_⟩
  have eq := present_net (s := fun e => e ∈ r.edges) view scores (fun _ he => he)
    (fun i => iff_of_true (seen i) (keep i))
  rw [eq]
  have rel : Related (labels c (original V U)) (whole g w (original V U))
      (whole r w (original V U)) :=
    reduce_net tr inl_inj (fun x _ hx => off_label inl_inj x (fun hit => hx (sub hit)))
  exact rel.symm

end URMForestLift.Reduction.Incidence

namespace URMForestLift.Reduction.Graph
open Finset Summary.Bits Numbering Incidence URMTreewidth
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] [LinearOrder (Sym2 V)]
    {G : SimpleGraph V} {t n m : ℕ} {td : NiceTD V} {M : Finset (Sym2 V)} {ρ : V → ℚ} {u : V}

theorem RowMap.partial_injection {L : Source M ρ td} {g : V → Fin (t+1)}
    {x : Row (t+1) n m} (A : RowMap L x g) (fit : Program.InjectiveOnBag td.bag g) :
    PartialInjection (inRow (boundary M td) g (fun i => (A.priv i).val)) := by
  have bag : Program.InjectiveOnBag (boundary M td) g :=
    fun a ha b hb => fit a (mem_inter.mp ha).1 b (mem_inter.mp hb).1
  refine separate_slots (l := fromBag (boundary M td) g)
    (r := fun i => some (A.priv i).val) ?_ ?_ ?_
  · exact fun a b v ha hb =>
      ((fromBag_iff bag a v).mp ha).2.symm.trans ((fromBag_iff bag b v).mp hb).2
  · exact fun a b _ ha hb => A.priv.injective (Subtype.ext (Option.some.inj (ha.trans hb.symm)))
  · intro a i v ha hi
    have mem := ((fromBag_iff bag a v).mp ha).1
    exact (mem_sdiff.mp (A.priv i).property).2 ((Option.some.inj hi).symm ▸ mem)

def forget_view (L : Source M ρ td) {g : V → Fin (t+1)}
    (fit : Program.InjectiveOnBag td.bag g) (x : Row (t+1) n m) (A : RowMap L x g)
    (j : Fin (t+1)) (φ : ℚ ↪o ℚ)
    (old : ∀ i, (data M ρ).weight (A.name i).val = scaled φ (segment x i)) :
    Presentation (Forget.pairs x j) (segment x) L.reduced.tree.ends (data M ρ).weight
      ↑L.reduced.tree.edges := by
  let read := inRow (boundary M td) g (fun i => (A.priv i).val)
  have inj := A.partial_injection fit
  refine ⟨A.name,movedSlots j read,moved_inj j inj,?_,?_,?_⟩
  · intro i
    have pair : (Forget.pairs x j i).map (movedSlots j read) (movedSlots j read) =
        (x.2.2.1 i).map read read :=
      Prod.ext (moved_read j read (x.2.2.1 i).1) (moved_read j read (x.2.2.1 i).2)
    rw [pair]
    exact A.incidence i
  · intro i k le
    have cmp := (Piece.move_strict φ).monotone (rational_strict.monotone le)
    exact (old i).le.trans (cmp.trans (old k).ge)
  · intro i
    exact congrArg (fun q : ℚ ×ₗ Bool => (ofLex q).2) (old i).symm

/-- The retained full forest is unchanged, even when the old bag
vertex survives as a private branch point in the canonical row. -/
theorem forget_incidence (h : (NiceTD.forgetV u td).SubtreeValid G t)
    (L : Source M ρ td) {f g : V → Fin (t+1)}
    (fit : Program.InjectiveOnBag td.bag g) (stay : ∀ y ∈ td.bag.erase u, g y = f y)
    (x : Row (t+1) n m) (A : RowMap L x g) (φ : ℚ ↪o ℚ)
    (old : ∀ i, (data M ρ).weight (A.name i).val = scaled φ (segment x i))
    (ready : Cut.Ready M td g x) {out} (hz : Forget.branch x (g u) = some out) :
    Mapped M ρ (.forgetV u td) f (fun e => e ∈ L.g.edges) out
      (fun i => Cut.scale φ (vertexRank x i)) := by
  obtain ⟨nextFit,act,slots⟩ := forget_slots h.1 fit stay ready
  let view := forget_view L fit x A (g u) φ old
  have slot (i) : view.slot (RowJoin.embed (t+1) n 1 (.inl i)) =
      fromBag (boundary M (.forgetV u td)) f i :=
    (moved_bag (g u) (inRow (boundary M td) g (fun j => (A.priv j).val)) i).trans (slots i)
  have align : Aligned view φ := old
  have sub : boundary M (.forgetV u td) ⊆ boundary M td := by
    intro v hv
    obtain ⟨mem,sat⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨(mem_erase.mp mem).2,sat⟩
  have lift := lift_restrict L.reduced.trace sub view align
    (Forget.pairs_forest x (g u) ready.clean.forest)
  have run := L.run
  rw [L.pairs] at run lift
  unfold Forget.branch at hz
  split at hz
  · have result := map_scan h nextFit act (RowJoin.onBag 0 (vertexRank x))
      (RowJoin.terminals n 1 x.1) run L.safe view slot lift hz
    simpa only [RowJoin.onBag,Equiv.symm_apply_apply,Sum.elim] using result
  · contradiction

end
end URMForestLift.Reduction.Graph
#print axioms URMForestLift.Reduction.Incidence.lift_restrict
#print axioms URMForestLift.Reduction.Graph.RowMap.partial_injection
#print axioms URMForestLift.Reduction.Graph.forget_incidence
