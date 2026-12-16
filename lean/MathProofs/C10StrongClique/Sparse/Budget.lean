import MathProofs.C10StrongClique.Sparse.Rows

/-! A slot at a charged vertex pays for an optional internal edge or
an exterior edge. For uncharged vertices use the exterior row estimates,
combining the two ends of each matched pair before summing. -/

namespace C10Profile.Sparse
open Finset Ports Contacts

def entry (s : Data 1) (f : Index → ℕ) (x : Index) :=
  if active s x then 0 else f x

def fee (a b : ℕ) := min (a+b) (max (max a b) 2)

def total (s : Data 1) (f : Index → ℕ) :=
  ∑ i : Fin 6, fee (entry s f (side i false)) (entry s f (side i true))

def put (f : Index → ℕ) (x : Index) (k : ℕ) (y : Index) :=
  if y = x then k else f y

inductive Budget where
  | sum (mask : ℕ)
  | pair (i : Fin 6) (a b both : Budget)
  | hubs (x y : Index) (w : ℕ) (a b : Budget)

def check (d : ℕ) (l : Rel 1) (s : Data 1) (f : Index → ℕ) : Budget → Bool
  | .sum mask =>
    let t := { s with active := mask }
    decide (cost d l t + total t f ≤ target d)
  | .pair i a b both =>
    let x := side (n := 1) i false
    let y := side (n := 1) i true
    check d l s (put f x 0) a && check d l s (put f y 0) b &&
      check d l s (put (put f x 1) y 1) both
  | .hubs x y w a b => decide (Hubs l s x y w) &&
      check d l s (put f x 2) a && check d l s (put f y 2) b

private theorem by_pair (f : Index → ℕ) :
    ∑ x, f x = ∑ i : Fin 6, (f (side i false) + f (side i true)) := by
  let p := fun a : Fin 6 × Bool => side (n := 1) a.1 a.2
  have inj : Function.Injective p := by unfold p Function.Injective; decide
  let e := Equiv.ofBijective p ⟨inj,(show ∀ i, ∃ a, p a = i by unfold p; decide)⟩
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  exact sum_congr rfl (fun i _ => by rw [Fintype.sum_bool]; exact Nat.add_comm _ _)

variable {V : Type} [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel H.Adj] {c : Index ↪ V} {l : Rel 1} {s : Data 1} {d : ℕ}
    (ctx : Context G H c d l s)
include ctx

theorem alternatives (i : Fin 6) :
    let x := side (n := 1) i false
    let y := side (n := 1) i true
    (ext H c x).card = 0 ∨ (ext H c y).card = 0 ∨
      ((ext H c x).card ≤ 1 ∧ (ext H c y).card ≤ 1) := by
  dsimp only
  by_cases a : (ext H c (side i false)).card = 0
  · exact .inl a
  by_cases b : (ext H c (side i true)).card = 0
  · exact .inr (.inl b)
  obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero a)
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero b)
  exact .inr (.inr ⟨card_le_one.mpr fun _ l _ r =>
    (opposite ctx l hv).trans (opposite ctx r hv).symm,
    card_le_one.mpr fun _ l _ r => (opposite ctx hu l).symm.trans (opposite ctx hu r)⟩)

theorem budget (sym : ∀ x y, l x y = l y x) (f : Index → ℕ)
    (le : ∀ x, (ext H c x).card ≤ f x) (b : Budget) (ok : check d l s f b = true) :
    H.edgeFinset.card ≤ target d := by
  have update (g : Index → ℕ) (bound : ∀ i, (ext H c i).card ≤ g i) (x k)
      (t : (ext H c x).card ≤ k) : ∀ i, (ext H c i).card ≤ put g x k i := by
    intro i
    unfold put
    split
    · subst i; exact t
    exact bound i
  induction b generalizing f with
  | sum mask =>
    let t := {s with active := mask}
    have valid : cost d l t + total t f ≤ target d := of_decide_eq_true ok
    apply le_trans (tally (s := t) ctx.model ctx.sub ctx.strong ctx.cap sym)
    apply le_trans _ valid
    apply Nat.add_le_add_left
    rw [by_pair]
    apply sum_le_sum
    intro i _
    have a := le (side i false)
    have b := le (side i true)
    have h := alternatives ctx i
    dsimp only [entry,fee]
    cases p : active t (side i false) <;> cases q : active t (side i true) <;>
      simp only [Bool.false_eq_true,↓reduceIte] <;> omega
  | pair i a b both ha hb ht =>
    simp only [check,Bool.and_eq_true] at ok
    rcases alternatives ctx i with h|h|⟨p,q⟩
    · exact ha _ (update f le _ _ h.le) ok.1.1
    · exact hb _ (update f le _ _ h.le) ok.1.2
    · exact ht _ (update _ (update f le _ _ p) _ _ q) ok.2
  | hubs x y w a b ha hb =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases hubs ctx ok.1.1 with h|h
    · exact ha _ (update f le _ _ h) ok.1.2
    · exact hb _ (update f le _ _ h) ok.2

end C10Profile.Sparse
