import MathProofs.HasseJump.ExpressionExteriorCap
import MathProofs.HasseJump.CliqueProfile

/-! # Reusing the same cuts for directed covers

The profile lemma needs a labelled support, with no assumption on
its internal edges. Give each vertex its undirected row as a label,
then append the bit recording whether it sends a cover across the cut.
-/

namespace HasseJump.Clique.Search.Probe
open HasseTreedepth Param Finset Cuts
open Profiles (target)

private theorem labelled {V K : Type} [DecidableEq V] [DecidableEq K]
    (S : Finset V) (c : V → K) (i : K) :
    ∃ t : Term V K, t.verts = S ∧ ∀ x ∈ S, t.color x = c x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨.empty i,rfl,by simp⟩
  | @insert x S _ ih =>
    obtain ⟨t,supp,col⟩ := ih
    refine ⟨.fork (.leaf x (c x)) t,?_,?_⟩
    · rw [Term.verts,Term.verts,supp,singleton_union]
    · intro y hy
      by_cases e : y = x
      · subst y
        simp [Term.color,Term.verts]
      · rw [Term.color,Term.verts,if_neg (show y ∉ ({x} : Finset V) from
          fun h => e (mem_singleton.mp h))]
        exact col y ((mem_insert.mp hy).resolve_left e)

private theorem directed_row {p : Poset} {S : Finset (Fin p.code.N)}
    {x y : Fin p.code.N} (hx : x ∈ S) (hy : y ∈ S)
    (eq : row (target false p) S x = row (target false p) S y)
    (bit : sends (Covers p.code.rel) S x = sends (Covers p.code.rel) S y) :
    row (target true p) S x = row (target true p) S y := by
  have : IsStrictOrder _ p.code.rel := p.isPoset
  obtain ⟨t,rfl,col⟩ := labelled S (row (target false p) S) (∅,∅)
  have twins : t.Twins (und (Covers p.code.rel)) := by
    intro a ha b hb e
    rw [col a ha,col b hb] at e
    exact (same (target false p)).mp e
  have color : t.color x = t.color y := (col x hx).trans (eq.trans (col y hy).symm)
  exact (same (target true p)).mpr fun _ hz => profile twins hx hy color bit hz

theorem directed_load (p : Poset) (S : Finset (Fin p.code.N)) :
    load (target true p) S ≤ 2 * load (target false p) S := by
  let A := S.image (row (target true p) S)
  let B := S.image (row (target false p) S)
  have pick (r : ↥A) : ∃ x ∈ S, row (target true p) S x = r.val := mem_image.mp r.property
  choose rep inside name using pick
  let f : ↥A → ↥B × Bool := fun i =>
    (⟨row (target false p) S (rep i),mem_image_of_mem _ (inside i)⟩,
      sends (Covers p.code.rel) S (rep i))
  have inj : Function.Injective f := by
    intro i j h
    have e := directed_row (p := p) (inside i) (inside j)
      (congrArg Subtype.val (congrArg Prod.fst h)) (congrArg Prod.snd h)
    exact Subtype.ext ((name i).symm.trans (e.trans (name j)))
  rw [Nat.mul_comm]
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,A,B,load] using
    Fintype.card_le_of_injective f inj

theorem orient {p : Poset} {D : Finset (Fin p.code.N) → Prop} {b : ℕ}
    {S : Finset (Fin p.code.N)} (h : Exterior.Layout (target false p) D b S) :
    Exterior.Layout (target true p) D (b+b) S := by
  induction h with
  | base listed small => exact .base listed small
  | @split A B _ _ listed a c sep joint il ir =>
    refine .split il ir listed a c sep ?_
    have left := directed_load p A
    have right := directed_load p B
    omega

end HasseJump.Clique.Search.Probe
