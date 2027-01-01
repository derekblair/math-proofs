import MathProofs.HasseJump.WeightedLower
import MathProofs.HasseJump.WeightedProgram

/-! # The cost in directory entries of keeping all optimal rows

With zero debit, every retained row has positive multiplicity at the
empty prefix. Its directory entry is written even if the final bit is
false. Thus the register lower bound applies to the numerical packet
itself, independently of the order used for the ledger layout.
-/

namespace HasseJump.Clique.Verifier.Weighted.Ties
open Finset
open SignedDecisions (clip)
open Sparse (Ledger)

private theorem literal_entry {I A : Type} [Fintype I] [DecidableEq A]
    (n : ℕ) (bits : I → List Bool) (val : I → A) (i : I) :
    val i ∈ (Ledger.literal n bits val).layout := by
  rw [Ledger.mem_layout,Ledger.coeff,Ledger.eval_literal]
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun j : I =>
    if Ledger.fits [] (bits j) = true then (if val j = val i then 1 else 0) else (0 : ℕ))
    (fun _ _ => Nat.zero_le _) (mem_univ i))
  simp [Ledger.fits]

private theorem map_entry {A B : Type} [DecidableEq A] [DecidableEq B]
    {a : Ledger A} {g : A → B} {x : A} {y : B} (hx : x ∈ a.layout) (eq : g x = y) :
    y ∈ (a.map g).layout := by
  subst y
  rw [Ledger.mem_layout,Ledger.coeff] at hx
  rw [Ledger.mem_layout,Ledger.coeff,Ledger.eval_map]
  refine hx.trans_le ?_
  unfold Ledger.eval
  apply sum_le_sum
  intro e _
  apply Nat.mul_le_mul_left
  dsimp only
  by_cases h : e.1 = x
  · rw [if_pos h,if_pos (congrArg g h)]
  · rw [if_neg h]
    exact Nat.zero_le _

variable {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype K]

theorem mem_layout_of_table {xs : List V} (ks : List K) {w : V × V → ℤ}
    (clear : ∀ e, debit w e = 0) {t : Term V K} {z : Row V K}
    (hz : z ∈ table xs (clip w) t) : some z ∈ (book xs ks w t).layout := by
  induction t generalizing z with
  | empty i =>
    rw [table,mem_singleton] at hz
    subst z
    exact literal_entry 0 (fun _ : Unit => []) (fun _ => some (start V K)) ()
  | leaf v i =>
    rw [table] at hz
    obtain ⟨b,_,rfl⟩ := mem_image.mp hz
    exact literal_entry 2 Counter.leafBits (flags xs v i) b
  | paint i j t ih =>
    have src := hz
    rw [table] at src
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp src).1
    rw [book]
    refine map_entry (ih hx) ?_
    simp only [advance,if_pos hz]
  | link i j t ih =>
    have src := hz
    rw [table] at src
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp src).1
    rw [book]
    refine map_entry (ih hx) ?_
    simp only [advance,if_pos hz]
  | fork l r il ir =>
    have src := hz
    rw [table] at src
    have hc := (mem_filter.mp src).1
    rw [candidates] at hc
    obtain ⟨⟨⟨a,b⟩,p,q⟩,m,rfl⟩ := mem_image.mp hc
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_product.mp m).1
    have panel (u : Panel K) : u ∈ (Sparse.panel ks).layout :=
      literal_entry (ks.length * ks.length) (cells ks) id u
    rw [book]
    refine map_entry (x := ((some a,some b),p,q)) ?_ ?_
    · simp only [Ledger.prod_layout]
      exact ⟨⟨il ha,ir hb⟩,⟨panel p,panel q⟩⟩
    · have zero : toll (debit w) l r a.1.2 b.1.2 p q = 0 := by
        simp [toll,bill,clear]
      simp only [merge,if_pos (And.intro hz zero)]

theorem table_le_directory (xs : List V) (ks : List K) (w : V × V → ℤ)
    (clear : ∀ e, debit w e = 0) (t : Term V K) :
    (table xs (clip w) t).card ≤ (prepare xs ks w t).2.2.length := by
  have sub : (table xs (clip w) t).image some ⊆ (book xs ks w t).layout.toFinset := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact List.mem_toFinset.mpr (mem_layout_of_table ks clear hz)
  have inj : Function.Injective (@Option.some (Row V K)) := fun _ _ h => Option.some.inj h
  have le := (card_le_card sub).trans (List.toFinset_card_le _)
  rw [card_image_of_injective _ inj] at le
  simp only [prepare,directory,List.length_map]
  exact le

theorem directory_lower {A : Type} [DecidableEq A] [Fintype A]
    {xs : List (K × A)} (all : ∀ x, x ∈ xs) (ks : List K) (i : K) :
    (Fintype.card A + 1)^(Fintype.card K * 2) ≤
      (prepare xs ks (fun _ => 0) (Blocks.line i xs)).2.2.length :=
  (Blocks.lower all (clip (fun _ => 0)) i).trans
    (table_le_directory xs ks (fun _ => 0) (fun _ => rfl) (Blocks.line i xs))

end HasseJump.Clique.Verifier.Weighted.Ties
