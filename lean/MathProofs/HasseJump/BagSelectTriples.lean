import MathProofs.HasseJump.BagSelectScreen
import Mathlib.Data.Finset.Prod

/-! # The ranked objects of the weighted prefix count

Keep a separator together with two distinct full sides, in order.
Forgetting the sides gives the screened family. The two sets obtained
by adjoining the separator encode the triple without ambiguity.
-/

namespace HasseJump.Frontier.Detour.Select
open Finset Patch

variable {n k b : ℕ} {G : Fin n → Fin n → Bool} {U S X Y : Area n} {L : Finset (Area n)}

abbrev Triple (n : ℕ) := Area n × Area n × Area n

def triples (G : Fin n → Fin n → Bool) (L : Finset (Area n)) (b k : ℕ) (U : Area n) :=
  (screen G L b k U).biUnion fun S =>
    (fullParts G U S).offDiag.image (Prod.mk S)

theorem mem_triples :
    (S,X,Y) ∈ triples G L b k U ↔
      S ∈ screen G L b k U ∧ X ∈ fullParts G U S ∧ Y ∈ fullParts G U S ∧ X ≠ Y := by
  simp [triples,mem_offDiag]

theorem triples_card : (triples G L b k U).card =
    ∑ S ∈ screen G L b k U, (fullParts G U S).card * ((fullParts G U S).card - 1) := by
  unfold triples
  rw [card_biUnion]
  · refine sum_congr rfl fun W _ => ?_
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),offDiag_card,
      Nat.mul_sub,Nat.mul_one]
  intro W _ V _ diff
  refine disjoint_left.mpr fun z h g => ?_
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  obtain ⟨c,_,eq⟩ := mem_image.mp g
  exact diff (Prod.mk.inj eq).1.symm

theorem triples_weight (sym : ∀ x y, G x y = G y x) :
    (triples G L b k U).card = screenWeight G L b k U := by
  rw [triples_card,screenWeight_total sym]
  simp only [fullParts_eq sym,total,weight]

theorem triples_project :
    (triples G L b k U).image Prod.fst = screen G L b k U := by
  ext W
  constructor
  · intro h
    obtain ⟨⟨S,X,Y⟩,m,rfl⟩ := mem_image.mp h
    exact (mem_triples.mp m).1
  intro m
  have many : 2 ≤ (fullParts G U W).card := (mem_filter.mp m).2.2.2.2
  obtain ⟨X,x,Y,y,diff⟩ := one_lt_card.mp many
  exact mem_image.mpr ⟨(W,X,Y),mem_triples.mpr ⟨m,x,y,diff⟩,rfl⟩

theorem fullParts_component (h : X ∈ fullParts G U S) :
    X ⊆ U \ S ∧ ∃ v ∈ univ \ (univ \ (U \ S)), X = sideOf G univ (univ \ (U \ S)) v := by
  obtain ⟨v,m,rfl⟩ := mem_image.mp (mem_filter.mp h).1
  have off : v ∉ univ \ (U \ S) := fun a => (mem_sdiff.mp a).2 m
  exact ⟨fun _ a => ((mem_liveSide m).mp a).1,v,mem_sdiff.mpr ⟨mem_univ _,off⟩,
    Guide.growFrom_eq_sideOf off⟩

def encode (z : Triple n) := (z.1 ∪ z.2.1,z.1 ∪ z.2.2)

def decode (v : Area n × Area n) : Triple n :=
  (v.1 ∩ v.2,v.1 \ v.2,v.2 \ v.1)

theorem triple_code (sym : ∀ x y, G x y = G y x) {z : Triple n}
    (h : z ∈ triples G L b k U) :
    encode z ∈ U.powerset ×ˢ U.powerset ∧ decode (encode z) = z := by
  rcases z with ⟨W,A,B⟩
  obtain ⟨m,l,r,diff⟩ := mem_triples.mp h
  have sub := ((mem_screen sym).mp m).1.1
  obtain ⟨left,a⟩ := fullParts_component l
  obtain ⟨right,b'⟩ := fullParts_component r
  refine ⟨mem_product.mpr ⟨mem_powerset.mpr (union_subset sub (left.trans sdiff_subset)),
    mem_powerset.mpr (union_subset sub (right.trans sdiff_subset))⟩,?_⟩
  have apart : Disjoint A B := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact diff (Guide.sideOf_eq_of_mem sym (fun e => (mem_sdiff.mp e).2 (left hx)) a b' hx hy)
  have sep (x) : (x ∈ A → x ∉ W) ∧ (x ∈ B → x ∉ W) ∧ (x ∈ A → x ∉ B) :=
    ⟨fun h => (mem_sdiff.mp (left h)).2,fun h => (mem_sdiff.mp (right h)).2,
      fun h => disjoint_left.mp apart h⟩
  simp only [decode,encode,Prod.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> ext x <;> have hx := sep x <;>
    simp only [mem_union,mem_inter,mem_sdiff] <;> tauto

theorem screenWeight_bits (sym : ∀ x y, G x y = G y x) :
    screenWeight G L b k U ≤ 4^U.card := by
  rw [← triples_weight sym]
  have count : (triples G L b k U).card ≤ (U.powerset ×ˢ U.powerset).card := by
    refine card_le_card_of_injOn encode (fun _ m => (triple_code sym m).1) ?_
    intro v a w c eq
    exact (triple_code sym a).2.symm.trans ((congrArg decode eq).trans (triple_code sym c).2)
  rw [card_product,card_powerset,← mul_pow] at count
  exact count

end HasseJump.Frontier.Detour.Select
