import MathProofs.HasseJump.AnnotationLocal

/-! # Materialized tables of positive multiplicities

A temporary tag distinguishes the inputs of a many-to-one transition.
Store the output key in the tag so that finding its fiber does not require
running the transition again. Only the key and total survive the sum.
-/

namespace HasseJump.Clique.Verifier.Sparse
open Finset

structure Ledger (A : Type) where
  width : ℕ
  query : List Bool → Finset (A × ℕ)
  unique : ∀ p, Set.InjOn Prod.fst (query p : Set (A × ℕ))
  positive : ∀ p x, x ∈ query p → 0 < x.2

namespace Ledger
variable {I A B : Type}

def eval (a : Ledger A) (p : List Bool) (f : A → ℕ) : ℕ :=
  ∑ x ∈ a.query p, x.2 * f x.1

private def tag (f : I → A) : I ↪ I × A :=
  ⟨fun i => (i,f i),fun _ _ h => congrArg Prod.fst h⟩

private theorem tag_apply (f : I → A) (i : I) : tag f i = (i,f i) := rfl

private def group [DecidableEq A] (s : Finset (I × A)) (w : I → ℕ) : Finset (A × ℕ) :=
  (s.image Prod.snd).map (tag fun a => ∑ x ∈ s.filter (fun x => x.2 = a), w x.1)

private theorem group_unique [DecidableEq A] (s : Finset (I × A)) (w : I → ℕ) :
    Set.InjOn Prod.fst (group s w : Set (A × ℕ)) := by
  intro x hx y hy eq
  obtain ⟨a,_,rfl⟩ := mem_map.mp hx
  obtain ⟨b,_,rfl⟩ := mem_map.mp hy
  change a = b at eq
  rw [eq]

private theorem group_positive [DecidableEq A] (s : Finset (I × A)) (w : I → ℕ)
    (pos : ∀ x ∈ s, 0 < w x.1) (y : A × ℕ) (hy : y ∈ group s w) : 0 < y.2 := by
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  have mem : z ∈ s.filter (fun x => x.2 = z.2) := mem_filter.mpr ⟨hz,rfl⟩
  exact lt_of_lt_of_le (pos z hz)
    (single_le_sum (f := fun x : I × A => w x.1) (fun _ _ => Nat.zero_le _) mem)

private theorem group_eval [DecidableEq A] (s : Finset (I × A)) (w : I → ℕ) (f : A → ℕ) :
    (∑ y ∈ group s w, y.2 * f y.1) = ∑ x ∈ s, w x.1 * f x.2 := by
  have maps : ∀ x ∈ s, Prod.snd x ∈ s.image Prod.snd :=
    fun _ h => mem_image_of_mem Prod.snd h
  rw [group,sum_map,← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro a _
  change (∑ x ∈ s.filter (fun x => x.2 = a), w x.1) * f a = _
  rw [sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]

private def build [DecidableEq A] (n : ℕ) (s : List Bool → Finset I) (key : I → A)
    (w : I → ℕ) (pos : ∀ p x, x ∈ s p → 0 < w x) : Ledger A where
  width := n
  query p := group ((s p).map (tag key)) w
  unique _ := group_unique _ _
  positive p := group_positive _ _ (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact pos p x hx)

private theorem build_eval [DecidableEq A] (n : ℕ) (s : List Bool → Finset I) (key : I → A)
    (w : I → ℕ) (pos : ∀ p x, x ∈ s p → 0 < w x) (p : List Bool) (f : A → ℕ) :
    (build n s key w pos).eval p f = ∑ x ∈ s p, w x * f (key x) := by
  simp only [eval,build,group_eval,sum_map,tag_apply]

def fits : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => true
  | a :: p, b :: w => decide (a = b) && fits p w

theorem fits_iff (p w : List Bool) : fits p w = true ↔ agrees p w := by
  induction p generalizing w with
  | nil => simp [fits,agrees]
  | cons a p ih => cases w <;> simp [fits,agrees,ih]

def literal [Fintype I] [DecidableEq A] (n : ℕ) (bits : I → List Bool) (val : I → A) :
    Ledger A :=
  build n (fun p => univ.filter fun i => fits p (bits i) = true) val
    (fun _ => 1) (fun _ _ _ => Nat.zero_lt_one)

def map [DecidableEq B] (g : A → B) (a : Ledger A) : Ledger B :=
  build a.width a.query (fun x => g x.1) Prod.snd a.positive

def prod [DecidableEq A] [DecidableEq B] (a : Ledger A) (b : Ledger B) : Ledger (A × B) :=
  build (a.width + b.width) (fun p => a.query p ×ˢ b.query (p.drop a.width))
    (fun x => (x.1.1,x.2.1)) (fun x => x.1.2 * x.2.2) (by
      intro p x hx
      obtain ⟨l,r⟩ := mem_product.mp hx
      exact Nat.mul_pos (a.positive _ _ l) (b.positive _ _ r))

theorem eval_literal [Fintype I] [DecidableEq A] (n : ℕ) (bits : I → List Bool) (val : I → A)
    (p : List Bool) (f : A → ℕ) :
    (literal n bits val).eval p f =
      ∑ i, if fits p (bits i) = true then f (val i) else 0 := by
  simp only [literal,build_eval,sum_filter,one_mul]

theorem eval_map [DecidableEq B] (g : A → B) (a : Ledger A) (p : List Bool) (f : B → ℕ) :
    (a.map g).eval p f = a.eval p (fun x => f (g x)) := by
  rw [Ledger.map,build_eval,eval]

theorem eval_prod [DecidableEq A] [DecidableEq B] (a : Ledger A) (b : Ledger B)
    (p : List Bool) (f : A × B → ℕ) :
    (a.prod b).eval p f =
      a.eval p (fun x => b.eval (p.drop a.width) (fun y => f (x,y))) := by
  rw [Ledger.prod,build_eval]
  simp only [eval,sum_product,mul_sum,mul_assoc]

private theorem card_build [DecidableEq A] (n : ℕ) (s : List Bool → Finset I) (key : I → A)
    (w : I → ℕ) (pos : ∀ p x, x ∈ s p → 0 < w x) (p : List Bool) :
    ((build n s key w pos).query p).card ≤ (s p).card := by
  simp only [build,group,card_map]
  apply card_image_le.trans_eq
  rw [card_map]

theorem card_literal [Fintype I] [DecidableEq A] (n : ℕ) (bits : I → List Bool)
    (val : I → A) (p : List Bool) : ((literal n bits val).query p).card ≤ Fintype.card I := by
  unfold literal
  refine (card_build _ _ _ _ _ p).trans ?_
  exact card_le_univ _

theorem card_prod [DecidableEq A] [DecidableEq B] (a : Ledger A) (b : Ledger B)
    (p : List Bool) : ((a.prod b).query p).card ≤
      (a.query p).card * (b.query (p.drop a.width)).card := by
  unfold prod
  refine (card_build _ _ _ _ _ p).trans_eq ?_
  rw [card_product]

end Ledger
end HasseJump.Clique.Verifier.Sparse
