import MathProofs.PolyspacePoset.Headline

/-! A stack allocator for indexed bit operations. A strip of k elementary
operations can write k fresh bits. Gates read immutable operands. The
trace is a cost observation, never an array allocated by the evaluator.
A retained pair of computations is laid out back to back. A sequence
restores its stack pointer between the two computations. -/

namespace PolyspacePoset.Serial
open Machine

inductive Plan where
  | strip (bits : ℕ)
  | keep (a b : Plan)
  | reuse (a b : Plan)

def Plan.cost : Plan → Cost
  | .strip k => fixed k
  | .keep a b => together a.cost b.cost
  | .reuse a b => Machine.reuse a.cost b.cost

/-- Execute the allocation discipline in an arena with high endpoint
cap. The result is elapsed operations and the next unused address.
On a reuse edge the previous return buffer has already been copied
into the caller's space. -/
def Plan.place (cap : ℕ) : Plan → ℕ → Option (ℕ × ℕ)
  | .strip k, base =>
    if base+k ≤ cap then some (k,base+k) else none
  | .keep a b, base => do
    let (t,top) ← place cap a base
    let (u,last) ← place cap b top
    return (t+u,last)
  | .reuse a b, base => do
    let (t,top) ← place cap a base
    let (u,last) ← place cap b base
    return (t+u,max top last)

theorem placed (p : Plan) {base cap : ℕ} (h : base+p.cost.live ≤ cap) :
    p.place cap base = some (p.cost.time,base+p.cost.live) := by
  induction p generalizing base with
  | strip k => exact ite_eq_left h
  | keep a b l r =>
    change base+(a.cost.live+b.cost.live) ≤ cap at h
    rw [Plan.place,l (by omega)]
    change (do
      let (u,last) ← Plan.place cap b (base+a.cost.live)
      return (a.cost.time+u,last)) = _
    rw [r (by omega)]
    simp [Plan.cost,together,Nat.add_assoc]
  | reuse a b l r =>
    change base+max a.cost.live b.cost.live ≤ cap at h
    rw [Plan.place,l (by omega)]
    change (do
      let (u,last) ← Plan.place cap b base
      return (a.cost.time+u,max (base+a.cost.live) last)) = _
    rw [r (by omega)]
    simp [Plan.cost,Machine.reuse,Nat.add_max_add_left]

/-- Simultaneous upper bound by the time and live coordinates of
the reference computation. The multiplier is shared across all calls. -/
def Paid (b : ℕ) (p : Plan) (c : Cost) :=
  p.cost.time ≤ b*c.time ∧ p.cost.live ≤ b*c.live

variable {b i : ℕ} {p q : Plan} {x y : Cost}

theorem Paid.strip (hi : i ≤ b) : Paid b (.strip i) unit := by
  simp [Paid,Plan.cost,unit,fixed,hi]

theorem Paid.keep (h : Paid b p x) (g : Paid b q y) :
    Paid b (.keep p q) (together x y) := by
  unfold Paid at *
  simp only [Plan.cost,together,Nat.mul_add]
  exact ⟨Nat.add_le_add h.1 g.1,Nat.add_le_add h.2 g.2⟩

theorem Paid.reuse (h : Paid b p x) (g : Paid b q y) :
    Paid b (.reuse p q) (Machine.reuse x y) := by
  simp only [Paid,Plan.cost,Machine.reuse,Nat.mul_add]
  exact ⟨Nat.add_le_add h.1 g.1,max_le
    (h.2.trans (Nat.mul_le_mul_left _ (le_max_left ..)))
    (g.2.trans (Nat.mul_le_mul_left _ (le_max_right ..)))⟩

/-- Each iteration charges an actual strip of bit operations. Keep all
local storage until a caller explicitly recycles it. -/
def batch (step init : ℕ) (f : α → Plan) : List α → Plan
  | [] => .strip init
  | a::as => .keep (.keep (f a) (.strip step)) (batch step init f as)

theorem batch_paid {s : ℕ} (hs : s ≤ b) (hi : i ≤ b) (f : α → Plan) (g : α → Cost)
    (xs : List α) (h : ∀ a ∈ xs, Paid b (f a) (g a)) :
    Paid b (batch s i f xs) (bill ((xs : Multiset α).map g)) := by
  induction xs with
  | nil => simp [batch,Paid,Plan.cost,fixed,bill,hi]
  | cons a xs ih =>
    have l := ((h a List.mem_cons_self).keep (.strip hs)).keep
      (ih fun u hu => h u (List.mem_cons_of_mem _ hu))
    simpa only [batch,Paid,together,unit,bill,← Multiset.cons_coe,Multiset.map_cons,
      Multiset.sum_cons,Multiset.card_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using l

structure Run (α : Type) where
  out : α
  log : Plan

def Sim (b : ℕ) (a : Run α) (x : Job β) (view : α → β) : Prop :=
  view a.out = x.out ∧ Paid b a.log x.cost

end PolyspacePoset.Serial
