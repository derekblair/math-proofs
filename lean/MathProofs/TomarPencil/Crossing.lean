import MathProofs.TomarPencil.Subarrays

/-! Two axes with a common arc point and a common plane impose three small
subarrays on the same TD. They use a common triple in one affine column,
and pairwise disjoint triples in the other three affine columns. -/
namespace TomarPencil
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {A : Arc P L}

/-- A restriction on the array itself, before trying spread completions. -/
def TD.TripletWith (T : TD P L) (E : Finset P) (test : Finset P → Prop) : Prop :=
  ∃ U ∈ T.columns, U ≠ E ∧ ∃ S : Finset (Finset P), S.card = 3 ∧
    (∀ Y ∈ S, Nonempty (T.Subarray E Y) ∧ test Y) ∧
    ∀ Y ∈ S, ∀ Z ∈ S, Y ≠ Z → U ∩ Y = U ∩ Z ∧
      ∀ V ∈ T.columns, V ≠ E → V ≠ U → Disjoint (V ∩ Y) (V ∩ Z)

def TD.Triplet (T : TD P L) (E : Finset P) : Prop :=
  ∃ U ∈ T.columns, U ≠ E ∧ ∃ S : Finset (Finset P), S.card = 3 ∧
    (∀ Y ∈ S, Nonempty (T.Subarray E Y)) ∧
    ∀ Y ∈ S, ∀ Z ∈ S, Y ≠ Z → U ∩ Y = U ∩ Z ∧
      ∀ V ∈ T.columns, V ≠ E → V ≠ U → Disjoint (V ∩ Y) (V ∩ Z)

omit [DecidableEq L] in
theorem TD.TripletWith.forget {T : TD P L} {E : Finset P} {test : Finset P → Prop}
    (h : T.TripletWith E test) : T.Triplet E := by
  obtain ⟨U,u,n,D,k,j,m⟩ := h
  exact ⟨U,u,n,D,k,fun Y y => (j Y y).1,m⟩

namespace Axis
variable (F : Axis A) {o : P} {m : L}

omit [DecidableEq L] in
theorem contains_line (h : o ∈ A.block F.line) (k : o ∈ A.block m)
    (hm : m ∈ A.sec) : ∃ X ∈ F.planes, A.block m ⊆ X := by
  obtain ⟨x,hx,n⟩ := exists_mem_ne (show 1 < (A.block m).card by rw [A.block_card hm]; decide) o
  obtain ⟨X,hX,a⟩ := F.cover x (A.mem_block.mp hx).2
  refine ⟨X,hX,(F.closed _ hX).close _ hm ?_⟩
  exact one_lt_card.mpr ⟨x,mem_inter.mpr ⟨(A.mem_block.mp hx).1,a⟩,
    o,mem_inter.mpr ⟨(A.mem_block.mp k).1,F.common _ hX h⟩,n⟩

theorem crossing_with (G : Axis A) (h : o ∈ A.block F.line) (k : o ∈ A.block G.line)
    (diff : F.line ≠ G.line) {X : Finset P} (hx : X ∈ F.planes) (gx : X ∈ G.planes)
    {test : Finset P → Prop}
    (ok : ∀ Y, A.Closed Y → o ∈ Y → ¬ A.block F.line ⊆ Y → test Y) :
    F.design.TripletWith F.extra test := by
  have hu : F.part X ∈ F.groups := mem_image_of_mem _ hx
  let S := G.planes.erase X
  have sub (Y) (hy : Y ∈ S) : Y ∈ G.planes := (mem_erase.mp hy).2
  have meet (Y) (hy : Y ∈ S) : X ∩ Y = A.block G.line :=
    Arc.meet_eq (G.closed _ gx) (G.closed _ (sub _ hy)) (mem_erase.mp hy).1.symm
      (A.block_card G.sec) (G.common _ gx) (G.common _ (sub _ hy))
  have n (Y) (hy : Y ∈ S) : ¬ A.block F.line ⊆ Y := by
    intro e
    obtain ⟨z,hz,t⟩ := exists_mem_ne (show 1 < (A.block F.line).card by
      rw [A.block_card F.sec]; decide) o
    have a : z ∈ A.block G.line := by
      rw [← meet Y hy]; exact mem_inter.mpr ⟨F.common _ hx hz,e hz⟩
    exact t ((A.meet _ F.sec _ G.sec diff).unique
      ⟨(A.mem_block.mp hz).1,(A.mem_block.mp a).1⟩ ⟨(A.mem_block.mp h).1,(A.mem_block.mp k).1⟩)
  refine ⟨F.part X,mem_insert_of_mem hu,fun e => F.extra_new (e ▸ hu),S,
    by rw [show S = G.planes.erase X from rfl,card_erase_of_mem gx,G.four],
    fun Y hy => ⟨⟨F.subarray (G.closed _ (sub _ hy)) (n Y hy)⟩,
      ok Y (G.closed _ (sub _ hy)) (G.common _ (sub _ hy) k) (n Y hy)⟩,?_⟩
  intro Y hy Z hz ne
  have e (U) (u : U ∈ S) : F.part X ∩ U = A.block G.line \ A.block F.line := by
    rw [← meet U u]; ext x; simp only [part,mem_sdiff,mem_inter]; tauto
  refine ⟨(e Y hy).trans (e Z hz).symm,?_⟩
  intro V hv nv vn
  have v := (mem_insert.mp hv).resolve_left nv
  have eq := Arc.meet_eq (G.closed _ (sub Y hy)) (G.closed _ (sub Z hz)) ne
    (A.block_card G.sec) (G.common _ (sub Y hy)) (G.common _ (sub Z hz))
  apply disjoint_left.mpr
  intro x a b
  obtain ⟨xv,xy⟩ := mem_inter.mp a
  have xm : x ∈ A.block G.line := by rw [← eq]; exact mem_inter.mpr ⟨xy,(mem_inter.mp b).2⟩
  have xp : x ∈ F.part X := mem_sdiff.mpr ⟨G.common _ gx xm,
    fun xh => (F.group_in v xv).2 (A.mem_block.mp xh).1⟩
  exact vn (F.col_unique hv (mem_insert_of_mem hu) xv xp)

theorem crossing (G : Axis A) (h : o ∈ A.block F.line) (k : o ∈ A.block G.line)
    (diff : F.line ≠ G.line) {X : Finset P} (hx : X ∈ F.planes) (gx : X ∈ G.planes) :
    F.design.Triplet F.extra :=
  (F.crossing_with G h k diff hx gx (test := fun _ => True) (fun _ _ _ _ => trivial)).forget

end Axis
end TomarPencil
