import MathProofs.C10StrongClique.Contacts.Cycle

/-! Bound the number of selected exterior edges at a root, then check
incompatibilities between roots without enumerating the exterior graph. -/

namespace C10Profile.Contacts
open Ports Finset

variable {n d : ℕ} {l : Rel n} {s : Data n} {x : P n}

inductive Rule (n : ℕ) where
  | full
  | miss (i : Fin (n+5)) (p q : ℕ)
  | clash (b : Collision n)
  | share (a : Claim n)
  | reach (p : List (ℕ × ℕ))
  | once (r : Circuit n)
deriving Inhabited

def ok (d : ℕ) (l : Rel n) (s : Data n) (x : P n) : Rule n → Bool
  | .full => decide (d ≤ (row l x).card)
  | .miss i p q => decide (Denied d l s x (side i false) p ∧ Denied d l s x (side i true) q)
  | .clash b => decide (Separate d l s x x b)
  | .share a => decide (Forced d l s x a)
  | .reach p => decide (Reaches l x p)
  | .once r => decide (Ring d l s x x r)

def limit (d : ℕ) (l : Rel n) : Rule n → ℕ
  | .share a => d - (row l (dest a)).card
  | .reach _ => d - (n+5)
  | .once _ => 1
  | _ => 0

open scoped Classical

variable {V : Type} [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj]
  [DecidableRel H.Adj] {c : P n ↪ V}

theorem limit_sound (ctx : Context G H c d l s) (r : Rule n) (a : ok d l s x r = true) :
    (ext H c x).card ≤ limit d l r := by
  cases r with
  | full =>
    have h : d ≤ (row l x).card := of_decide_eq_true a
    apply le_of_eq
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨e,o⟩ := mem_filter.mp hz
    exact (slack ctx.model ctx.cap (ctx.sub ((H.mem_neighborFinset _ _).mp e))
      (outside l x o)).not_ge h
  | miss i p q =>
    have h : Denied d l s x (side i false) p ∧ Denied d l s x (side i true) q :=
      of_decide_eq_true a
    apply le_of_eq
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨b,j⟩ := contact ctx hz i (fun b => by cases b; exact h.1.1; exact h.2.1)
    cases b
    · exact prohibited ctx hz h.1 j
    · exact prohibited ctx hz h.2 j
  | clash b =>
    have h : Separate d l s x x b := of_decide_eq_true a
    apply le_of_eq
    apply card_eq_zero.mpr
    exact eq_empty_of_forall_notMem (fun _ hz => diff ctx hz hz h rfl)
  | share b => exact capacity ctx (a := b) (of_decide_eq_true a)
  | reach p => exact reach_bound ctx (p := p) (of_decide_eq_true a)
  | once r =>
    have h : Ring d l s x x r := of_decide_eq_true a
    exact card_le_one.mpr fun _ hz _ hw => same ctx hz hw h

/-- A fork certifies that at least one of two roots has no selected
exterior edge. A common end closes a cycle. Distinct ends close a cycle
or augment the matching. -/
inductive Split (n : ℕ) where
  | done
  | fork (x y : P n) (b : Collision n) (r : Together n) (left right : Split n)

def erase (f : P n → ℕ) (x : P n) (i : P n) := if i = x then 0 else f i

def price (d : ℕ) (l : Rel n) (s : Data n) (f : P n → ℕ) : Split n → Bool
  | .done => decide (cost d l s + ∑ i, f i ≤ target d)
  | .fork x y b r left right =>
    (decide (Separate d l s x y b) && linked d l s x y r) &&
      price d l s (erase f x) left && price d l s (erase f y) right

noncomputable def charge (s : Data n) (H : SimpleGraph V) [DecidableRel H.Adj] (c : P n ↪ V)
    (x : P n) : ℕ := by
  classical
  exact if active s x then 0 else (ext H c x).card

theorem price_sound (ctx : Context G H c d l s) (tree : Split n) (f : P n → ℕ)
    (bound : ∀ i, charge s H c i ≤ f i) (good : price d l s f tree = true) :
    H.edgeFinset.card ≤ cost d l s + ∑ i, charge s H c i →
      H.edgeFinset.card ≤ target d := by
  intro total
  induction tree generalizing f with
  | done =>
    exact total.trans ((Nat.add_le_add_left (sum_le_sum (fun i _ => bound i)) _).trans
      (of_decide_eq_true good))
  | fork x y b r left right hl hr =>
    simp only [price,Bool.and_eq_true,decide_eq_true_eq] at good
    have trim (u) (empty : ¬ (ext H c u).Nonempty) (i) : charge s H c i ≤ erase f u i := by
      by_cases h : i = u
      · subst i
        simp [charge,not_nonempty_iff_eq_empty.mp empty]
      · simpa [erase,h] using bound i
    by_cases a : (ext H c x).Nonempty
    · apply hr _ (trim y ?_) good.2
      obtain ⟨z,hz⟩ := a
      rintro ⟨w,hw⟩
      exact diff ctx hz hw good.1.1.1 (linked_eq ctx hz hw good.1.1.2)
    · exact hl _ (trim x a) good.1.2

structure Plan (n : ℕ) where
  data : Data n
  rules : List (Rule n)
  tree : Split n

def Plan.f (p : Plan n) (d : ℕ) (l : Rel n) (x : P n) :=
  if active p.data x then 0 else limit d l p.rules[x.val]!

def Valid (d : ℕ) (l u : Rel n) (p : Plan n) :=
  Enough d l u p.data ∧ (∀ x y, l x y = l y x) ∧
    (∀ x, active p.data x = false → ok d l p.data x p.rules[x.val]! = true) ∧
    price d l p.data (p.f d l) p.tree = true

instance (u : Rel n) (p : Plan n) : Decidable (Valid d l u p) := by unfold Valid; infer_instance

theorem sound {u : Rel n} (m : Model G H c l u)
    (sub : H ≤ G) (strong : StrongEdges G H) (free : Free G) (cap : ∀ z, G.degree z ≤ d)
    (small : SmallMatching H (n+5)) (p : Plan n) (h : Valid d l u p) : H.edgeFinset.card ≤ target d := by
  have ctx : Context G H c d l p.data := ⟨enclose m free cap h.1,sub,strong,free,cap,small⟩
  apply price_sound ctx p.tree (p.f d l) _ h.2.2.2
  · exact tally (s := p.data) ctx.model sub strong cap h.2.1
  intro x
  cases b : active p.data x with
  | true => simp [charge,Plan.f,b]
  | false =>
    simpa [charge,Plan.f,b] using limit_sound ctx p.rules[x.val]! (h.2.2.1 x b)

end C10Profile.Contacts
