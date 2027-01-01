import URMIncSlots

namespace URMForestLift.Reduction.Graph
open Finset Summary.Bits Numbering Incidence URMTreewidth
noncomputable section
variable {Y : Type} [LinearOrder Y] [Fintype Y] [LinearOrder (Sym2 Y)]
    {t n m j : ℕ} {f : Y → Fin (t+1)} {M : Finset (Sym2 Y)} {ρ : Y → ℚ}
    {td : NiceTD Y} {G : SimpleGraph Y}

def Mapped (M : Finset (Sym2 Y)) (ρ : Y → ℚ) (td : NiceTD Y) (f : Y → Fin (t+1))
    (s : Sym2 Y → Prop) (out : Output.Entry (t+1)) (v : Fin (t+1) → ℚ) :=
  ∃ src : Source M ρ td, (∀ e, e ∈ src.g.edges ↔ s e) ∧
    ∃ (D : RowMap src (canonical out.2.2.1) f) (ψ : ℚ ↪o ℚ),
      (∀ i, (data M ρ).weight (D.name i).val = scaled ψ (segment (canonical out.2.2.1) i)) ∧
      ∀ i, out.2.2.1.1 i = true → Cut.scale ψ (vertexRank (canonical out.2.2.1) i) = v i

theorem map_scan (valid : td.SubtreeValid G t) (fit : Program.InjectiveOnBag td.bag f)
    {a d : Fin (t+1) → Bool} (act : ∀ i, a i = true ↔ ∃ y ∈ boundary M td, f y = i)
    (u : RowJoin.V (t+1) n j → ℕ) {S : Fin m → ℕ ×ₗ Bool}
    {P : Fin m → RowJoin.V (t+1) n j × RowJoin.V (t+1) n j}
    (old : Finset (RowJoin.V (t+1) n j)) {φ : ℚ ↪o ℚ}
    {s : Sym2 Y → Prop} (run : On ends (data M ρ).weight (inputsAt M td) s)
    (safe : Preserved (data M ρ).weight (inputsAt M td) s)
    {p : Sym2 Y → Y × Y} {A : Set (Sym2 Y)}
    (view : Presentation P S p (data M ρ).weight A)
    (bag : ∀ i, view.slot (RowJoin.embed (t+1) n j (.inl i)) = fromBag (boundary M td) f i)
    (lift : Lifted view φ (boundary M td) ends s)
    {out} (hz : RowJoin.scanSlots a d u S P old = some out) :
    Mapped M ρ td f s out (fun i => Cut.scale φ (u (RowJoin.embed (t+1) n j (.inl i)))) := by
  obtain ⟨src,eq⟩ := source_of_run valid run safe
  have inj : Program.InjectiveOnBag (boundary M td) f :=
    fun i hi l hl => fit i (mem_inter.mp hi).1 l (mem_inter.mp hl).1
  obtain ⟨lab,slots⟩ := Incidence.slots view.inj inj act bag
  have rel := lift.2
  have orig : whole src.g (data M ρ).weight (original Y (RowJoin.V (t+1) n j)) =
      net ends (data M ρ).weight s (original Y (RowJoin.V (t+1) n j)) := by
    unfold whole
    rw [src.pairs,show (fun e => e ∈ src.g.edges) = s from funext fun e => propext (eq e)]
  rw [← orig] at rel
  obtain ⟨ψ,disp,pins⟩ := scan_display a d u S P old φ (padded_inj view.inj) inl_inj
    lab slots src.reduced rel hz
  obtain ⟨D,weights⟩ := row_of_display (f := f) src
    (fun i => (strip_pad view.slot _).trans (bag i)) disp
  have flags := (RowJoin.scan_read a d u S P old hz).active
  exact ⟨src,eq,D,ψ,weights,fun i hi => pins i (by rw [← flags]; exact hi)⟩

end
end URMForestLift.Reduction.Graph
#print axioms URMForestLift.Reduction.Graph.map_scan
