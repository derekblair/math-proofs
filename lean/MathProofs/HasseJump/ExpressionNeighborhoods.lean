import MathProofs.HasseJump.ExpressionProfileCost

/-! # One extra bit per undirected neighbourhood

If two vertices with identical undirected neighbours both send
a cover, the direction of every incident cover agrees. A disagreement
would give a length-three chain with adjacent endpoints.
-/

namespace HasseJump.Clique.Search.Profiles
open HasseTreedepth Param Finset

variable (p : Poset)

local instance decidableAdj (x y : Fin p.code.N) : Decidable (und (Covers p.code.rel) x y) :=
  inferInstanceAs (Decidable (Covers p.code.rel x y ∨ Covers p.code.rel y x))

def adjacent (x : Fin p.code.N) := univ.filter fun y => und (Covers p.code.rel) x y

def diversity := (univ.image (adjacent p)).card

private theorem out_copy {x y z : Fin p.code.N} (e : adjacent p x = adjacent p y)
    (bit : sends (Covers p.code.rel) ∅ x = sends (Covers p.code.rel) ∅ y)
    (h : Covers p.code.rel x z) : Covers p.code.rel y z := by
  have : IsStrictOrder _ p.code.rel := p.isPoset
  have mem (a b : Fin p.code.N) : b ∈ adjacent p a ↔ und (Covers p.code.rel) a b := by
    simp [adjacent]
  by_contra bad
  have hit := (mem x z).mpr (.inl h)
  rw [e] at hit
  have zy := ((mem y z).mp hit).resolve_left bad
  have yes := bit.symm.trans (sends_iff.mpr ⟨z,by simp,h⟩)
  obtain ⟨w,_,yw⟩ := sends_iff.mp yes
  have last := (mem y w).mpr (.inl yw)
  rw [← e] at last
  exact shortcut h zy yw ((mem x w).mp last)

theorem one_bit {x y : Fin p.code.N} (e : adjacent p x = adjacent p y)
    (bit : sends (Covers p.code.rel) ∅ x = sends (Covers p.code.rel) ∅ y) :
    project p x = project p y := by
  have : IsStrictOrder _ p.code.rel := p.isPoset
  apply (directed_twins p x y).mpr
  intro z
  have out : Covers p.code.rel x z ↔ Covers p.code.rel y z :=
    ⟨out_copy p e bit,out_copy p e.symm bit.symm⟩
  have both : und (Covers p.code.rel) x z ↔ und (Covers p.code.rel) y z := by
    have h : z ∈ adjacent p x ↔ z ∈ adjacent p y := by rw [e]
    simpa only [adjacent,mem_filter,mem_univ,true_and] using h
  refine ⟨out,fun zx => (both.mp (.inr zx)).resolve_left ?_,
    fun zy => (both.mpr (.inr zy)).resolve_left ?_⟩
  · exact fun yz => irrefl_of p.code.rel z (trans_of p.code.rel zx.1 (out.mpr yz).1)
  · exact fun xz => irrefl_of p.code.rel z (trans_of p.code.rel zy.1 (out.mp xz).1)

theorem classes_le : (quotient p).code.N ≤ diversity p * 2 := by
  let A := univ.image (adjacent p)
  let f : Fin (quotient p).code.N → (↥A × Bool) := fun i =>
    (⟨adjacent p (embed p i),mem_image_of_mem _ (mem_univ _)⟩,
      sends (Covers p.code.rel) ∅ (embed p i))
  have inj : Function.Injective f := by
    intro i j h
    have same : adjacent p (embed p i) = adjacent p (embed p j) :=
      congrArg Subtype.val (congrArg Prod.fst h)
    have eq := one_bit p same (congrArg Prod.snd h)
    rwa [project_embed,project_embed] at eq
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe,
    A,diversity] using Fintype.card_le_of_injective f inj

theorem diversity_le : diversity p ≤ (quotient p).code.N := by
  have sub : univ.image (adjacent p) ⊆ univ.image (fun i => adjacent p (embed p i)) := by
    intro s h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    refine mem_image.mpr ⟨project p x,mem_univ _,?_⟩
    ext y
    have eq := (directed_twins p _ _).mp (project_embed p (project p x)) y
    rw [adjacent,adjacent,mem_filter,mem_filter]
    exact and_congr Iff.rfl (or_congr eq.1 eq.2)
  exact (card_le_card sub).trans (card_image_le.trans (by simp; exact le_rfl))

end HasseJump.Clique.Search.Profiles
