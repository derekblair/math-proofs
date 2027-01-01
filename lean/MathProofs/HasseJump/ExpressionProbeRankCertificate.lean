import MathProofs.HasseJump.ExpressionProbeRankTests

/-! # A lower certificate for a constrained cut

At a required vertex one may take both its unit vector and its adjacency
row. At a free vertex at most one is allowed. Independence of this single
family gives a lower bound for every cut realizing the prescribed split.
-/

namespace HasseJump.Clique.Search.Probe
open Finset

variable {V : Type} [DecidableEq V] [Fintype V]

private noncomputable def rejoin (A : Finset V)
    (P : Submodule (ZMod 2) (↥(univ \ A) → ZMod 2)) :
    ((↥A → ZMod 2) × ↥P) →ₗ[ZMod 2] (V → ZMod 2) where
  toFun u x := if h : x ∈ A then u.1 ⟨x,h⟩ else u.2.val ⟨x,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩
  map_add' u v := by
    funext x
    by_cases h : x ∈ A <;> simp [h]
  map_smul' c u := by
    funext x
    by_cases h : x ∈ A <;> simp [h]

variable (G : V → V → Prop) [DecidableRel G]

def pairVector (p : V × Bool) (x : V) : ZMod 2 :=
  bif p.2 then (if G p.1 x then 1 else 0) else (if x = p.1 then 1 else 0)

/-- Restricting to the exterior puts every selected vector in the row
space of the cut. The inside coordinates cost at most one per vertex. -/
theorem independent_bound (A : Finset V) (B : Finset (V × Bool))
    (inside : ∀ p ∈ B, p.1 ∈ A)
    (ind : LinearIndependent (ZMod 2) (fun p : ↥B => pairVector G p.val)) :
    B.card ≤ A.card + cutRank G A := by
  let M := crossMatrix G A (univ \ A)
  let P := Submodule.span (ZMod 2) (Set.range M.row)
  have outside (p : ↥B) : (fun z : ↥(univ \ A) => pairVector G p.val z.val) ∈ P := by
    rcases p with ⟨⟨v,b⟩,hv⟩
    have mem : v ∈ A := inside _ hv
    cases b with
    | false =>
      have eq : (fun z : ↥(univ \ A) => pairVector G (v,false) z.val) = 0 := by
        funext z
        have ne : z.val ≠ v := fun e => (mem_sdiff.mp z.property).2 (e.symm ▸ mem)
        simp [pairVector,ne]
      change (fun z : ↥(univ \ A) => pairVector G (v,false) z.val) ∈ P
      rw [eq]
      exact P.zero_mem
    | true =>
      change M.row ⟨v,mem⟩ ∈ Submodule.span (ZMod 2) (Set.range M.row)
      exact Submodule.subset_span ⟨_,rfl⟩
  let code (p : ↥B) : (↥A → ZMod 2) × ↥P :=
    (fun x => pairVector G p.val x.val,⟨_,outside p⟩)
  have independent : LinearIndependent (ZMod 2) code := by
    apply LinearIndependent.of_comp (rejoin A P)
    have e : (rejoin A P) ∘ code = (fun p : ↥B => pairVector G p.val) := by
      funext p x
      by_cases h : x ∈ A <;> simp [code,rejoin,h]
    rw [e]
    exact ind
  have bound := independent.fintype_card_le_finrank
  rw [Fintype.card_coe,Module.finrank_prod,Module.finrank_pi,Fintype.card_coe] at bound
  rw [cutRank,Matrix.rank_eq_finrank_span_row]
  exact bound

def RankCertificate (T W S : Finset V) : Prop :=
  T ∩ S = W ∧ ∃ B : Finset (V × Bool),
    (∀ p ∈ B, p.1 ∈ univ \ (T \ W)) ∧
    (∀ p ∈ B, ∀ q ∈ B, p.1 ∉ W → p.1 = q.1 → p = q) ∧
    LinearIndependent (ZMod 2) (fun p : ↥B => pairVector G p.val) ∧
    (univ \ (T \ W)).card + cutRank G S ≤ B.card

variable {G} {T W S : Finset V}

theorem RankCertificate.minimum (cert : RankCertificate G T W S)
    (A : Finset V) (split : T ∩ A = W) : cutRank G S ≤ cutRank G A := by
  obtain ⟨_,B,ok,unique,ind,size⟩ := cert
  let U := univ \ (T \ W)
  have must : W ⊆ A := by rw [← split]; exact inter_subset_right
  have sub : A ⊆ U := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _,fun bad => ?_⟩
    apply (mem_sdiff.mp bad).2
    rw [← split]
    exact mem_inter.mpr ⟨(mem_sdiff.mp bad).1,hx⟩
  let C := B.filter fun p => p.1 ∈ A
  let D := B.filter fun p => p.1 ∉ A
  let inc (p : ↥C) : ↥B := ⟨p.val,(mem_filter.mp p.property).1⟩
  have one : Function.Injective inc :=
    fun _ _ e => Subtype.ext (congrArg (fun p : ↥B => p.val) e)
  have localBound : C.card ≤ A.card + cutRank G A :=
    independent_bound G A C (fun _ m => (mem_filter.mp m).2) (ind.comp inc one)
  have inj : Set.InjOn Prod.fst (D : Set (V × Bool)) := by
    intro p hp q hq eq
    obtain ⟨m,h⟩ := mem_filter.mp hp
    exact unique p m q (mem_filter.mp hq).1 (fun z => h (must z)) eq
  have rest : D.image Prod.fst ⊆ U \ A := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨m,h⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨ok p m,h⟩
  have other := card_le_card rest
  rw [card_image_of_injOn inj] at other
  have total : C.card + D.card = B.card :=
    card_filter_add_card_filter_not (fun p : V × Bool => p.1 ∈ A)
  have diff := card_sdiff_add_card_eq_card sub
  change U.card + cutRank G S ≤ B.card at size
  omega

theorem certified_oracle (sym : ∀ x y, G x y → G y x)
    (solve : Finset V → Finset V → Finset V)
    (cert : ∀ T W, W ⊆ T → RankCertificate G T W (solve T W)) :
    ∃ ask : Oracle V, Separates G ask ∧ ∀ T W,
      (ask T W).side = solve T W ∧ (ask T W).price = cutRank G (solve T W) :=
  rank_oracle G sym solve fun T W sub =>
    ⟨(cert T W sub).1,(cert T W sub).minimum⟩

end HasseJump.Clique.Search.Probe
