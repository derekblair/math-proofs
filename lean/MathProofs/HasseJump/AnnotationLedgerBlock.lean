import MathProofs.HasseJump.AnnotationLedger

/-! # Comparing concrete rows with the annotation block specification

The decoding map may identify different concrete rows. Compare evaluations
on all functions of the decoded key, which adds those rows automatically.
-/

namespace HasseJump.Clique.Verifier.Sparse.Ledger
open Finset

variable {I A B C D : Type}

structure Matches (a : Ledger A) (b : Block B) (read : A → B) : Prop where
  width : a.width = b.width
  eval : ∀ p f, a.eval p (fun x => f (read x)) = (b.query p).eval f

theorem literal_matches [Fintype I] [DecidableEq A] (n : ℕ) (bits : I → List Bool)
    (val : I → A) (read : A → B) (inj : Function.Injective bits) :
    (literal n bits val).Matches
      (Block.literal n (Counter.choices bits (fun i => read (val i)))) read := by
  classical
  refine ⟨rfl,?_⟩
  intro p f
  have one : Set.InjOn (fun i => (bits i,read (val i))) ↑(univ : Finset I) :=
    fun _ _ _ _ eq => inj (congrArg Prod.fst eq)
  simp only [eval_literal,Block.literal,Bins.eval_push,Bins.eval_unit,
    sum_filter,Counter.choices,sum_image one]
  apply sum_congr rfl
  intro i _
  by_cases h : agrees p (bits i)
  · rw [if_pos ((fits_iff p _).mpr h),if_pos h]
  · rw [if_neg (mt (fits_iff p _).mp h),if_neg h]

theorem nil_matches [DecidableEq A] (x : A) (read : A → B) :
    (literal 0 (fun _ : Unit => []) (fun _ => x)).Matches
      (Block.literal 0 {([],read x)}) read := by
  classical
  have one : Counter.choices (fun _ : Unit => []) (fun _ => read x) = {([],read x)} := by
    ext z
    rw [Counter.choices,mem_image,mem_singleton]
    exact ⟨fun ⟨_,_,e⟩ => e.symm,fun e => ⟨(),mem_univ _,e.symm⟩⟩
  rw [← one]
  exact literal_matches 0 (fun _ : Unit => []) (fun _ => x) read
    (fun _ _ _ => Subsingleton.elim _ _)

variable {a : Ledger A} {b : Block B} {read : A → B}
  {c : Ledger C} {d : Block D} {r : C → D}

theorem Matches.map [DecidableEq C] (h : a.Matches b read) (f : A → C) (g : B → D)
    (r : C → D) (comm : ∀ x, r (f x) = g (read x)) :
    (a.map f).Matches (b.map g) r := by
  refine ⟨h.width,?_⟩
  intro p w
  rw [eval_map,Block.map,Bins.eval_push]
  simp only [comm]
  exact h.eval p (fun y => w (g y))

theorem Matches.prod [DecidableEq A] [DecidableEq C] (h : a.Matches b read)
    (k : c.Matches d r) :
    (a.prod c).Matches (b.prod d) (fun x => (read x.1,r x.2)) := by
  refine ⟨congrArg₂ Nat.add h.width k.width,?_⟩
  intro p f
  rw [eval_prod,h.width,Block.prod,Bins.eval_times]
  have right (x : A) :
      c.eval (p.drop b.width) (fun y => f (read x,r y)) =
        (d.query (p.drop b.width)).eval (fun z => f (read x,z)) :=
    k.eval _ (fun z => f (read x,z))
  simp only [right]
  exact h.eval p (fun y => (d.query (p.drop b.width)).eval (fun z => f (y,z)))

theorem Matches.stored (h : a.Matches b read) {p : List Bool} {x : A × ℕ}
    (hx : x ∈ a.query p) : read x.1 ∈ (b.query p).keys := by
  classical
  by_contra absent
  let f : B → ℕ := fun y => if y = read x.1 then 1 else 0
  have zero : (b.query p).eval f = 0 := by
    apply sum_eq_zero
    intro y hy
    have ne : y ≠ read x.1 := fun e => absent (e ▸ hy)
    simp only [f,if_neg ne,mul_zero]
  have le : x.2 * f (read x.1) ≤ a.eval p (fun k => f (read k)) :=
    single_le_sum (f := fun z : A × ℕ => z.2 * f (read z.1)) (fun _ _ => Nat.zero_le _) hx
  rw [h.eval,zero] at le
  exact (not_le_of_gt (a.positive p x hx)) (by simpa [f] using le)

end HasseJump.Clique.Verifier.Sparse.Ledger
