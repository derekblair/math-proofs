import MathProofs.PolyspacePoset.Signed

/-! Generate all monomials independently of the core order. A sign
condition follows its monomial through the recursion. This permits
one midpoint evaluator per term, without enumerating the core words. -/

namespace PolyspacePoset.Volume

open Finset

inductive Component (α : Type)
  | single (a : α)
  | pair (a b : α)
  deriving DecidableEq

variable {α : Type}

def product (a b : Form α) : Form α :=
  ⟨a.coeff*b.coeff,a.factors ++ b.factors,a.tests ++ b.tests⟩

def initial : Form α := ⟨1,[],[]⟩

def endpointValue (q : α → ℚ) : Endpoint α → ℚ
  | .lo L => lower q L
  | .hi U => upper q U

def selected (q : α → ℚ) (g : Gate α) : Bool :=
  decide (lower q g.L < upper q g.U) == g.want

def value (q : α → ℚ) (t : Form α) : ℚ :=
  if t.tests.all (selected q) then t.coeff * (t.factors.map (endpointValue q)).prod else 0

theorem value_mul (q : α → ℚ) (a b : Form α) :
    value q (product a b) = value q a * value q b := by
  simp only [value,product,List.all_append,List.map_append,List.prod_append,Int.cast_mul]
  cases a.tests.all (selected q) <;> cases b.tests.all (selected q) <;> simp
  ring

def labels : Component α → ℕ
  | .single _ => 1
  | .pair _ _ => 2

def ways : Component α → ℕ
  | .single _ => 2
  | .pair _ _ => 6

variable [PartialOrder α] [DecidableLT α]

def predSet (H : Finset α) (x : α) := H.filter (· < x)
def succSet (H : Finset α) (x : α) := H.filter (x < ·)

def alternatives (H : Finset α) : Component α → List (Form α)
  | .single a => [⟨2,[.hi (succSet H a)],[]⟩,⟨-2,[.lo (predSet H a)],[]⟩]
  | .pair a b =>
    let A := Endpoint.lo (predSet H a)
    let B := Endpoint.hi (succSet H a)
    let C := Endpoint.lo (predSet H b)
    let D := Endpoint.hi (succSet H b)
    let g := fun w => Gate.mk (succSet H a) (predSet H b) w
    [⟨2,[B,D],[]⟩,⟨-2,[A,D],[]⟩,⟨2,[A,C],[]⟩,⟨-2,[B,C],[g false]⟩,
      ⟨-1,[B,B],[g true]⟩,⟨-1,[C,C],[g true]⟩]

def factor (H : Finset α) (q : α → ℚ) : Component α → ℚ
  | .single a => upper q (succSet H a) - lower q (predSet H a)
  | .pair a b =>
    let A := lower q (predSet H a)
    let B := upper q (succSet H a)
    let C := lower q (predSet H b)
    let D := upper q (succSet H b)
    (B-A)*(D-C) - (if C < B then (B-C)^2/2 else 0)

theorem alternatives_eval (H : Finset α) (q : α → ℚ) (c : Component α) :
    ((alternatives H c).map (value q)).sum = 2 * factor H q c := by
  cases c with
  | single a => simp [alternatives,value,endpointValue,factor]; ring
  | pair a b =>
    by_cases h : lower q (predSet H b) < upper q (succSet H a) <;>
      simp [alternatives,value,endpointValue,factor,selected,h] <;> ring

def generate (H : Finset α) : List (Component α) → Form α → List (Form α)
  | [], t => [t]
  | c::cs, t => (alternatives H c).flatMap fun u => generate H cs (product t u)

theorem generate_length (H : Finset α) (cs : List (Component α)) (t : Form α) :
    (generate H cs t).length = (cs.map ways).prod := by
  induction cs generalizing t with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp [generate,alternatives,ways,ih] <;> omega

theorem sum_flat {β γ δ : Type} [AddCommMonoid δ] (s : List β) (f : β → List γ) (g : γ → δ) :
    ((s.flatMap f).map g).sum = (s.map fun x => ((f x).map g).sum).sum := by
  induction s <;> simp_all

theorem generate_value (H : Finset α) (cs : List (Component α)) (q : α → ℚ) (t : Form α) :
    ((generate H cs t).map (value q)).sum =
      value q t * 2^cs.length * (cs.map (factor H q)).prod := by
  induction cs generalizing t with
  | nil => simp [generate]
  | cons c cs ih =>
    have aux (us : List (Form α)) :
        (us.map fun u => ((generate H cs (product t u)).map (value q)).sum).sum =
        (us.map (value q)).sum * (value q t * 2^cs.length * (cs.map (factor H q)).prod) := by
      induction us with
      | nil => simp
      | cons u us hu =>
        rw [List.map_cons,List.sum_cons,ih,value_mul,hu,List.map_cons,List.sum_cons]
        ring
    rw [generate,sum_flat,aux,alternatives_eval,List.length_cons,List.map_cons,List.prod_cons,pow_succ]
    ring

structure Supported (H : Finset α) (t : Form α) : Prop where
  endpoints : ∀ e ∈ t.factors, (match e with | .lo L => L | .hi L => L) ⊆ H
  gates : ∀ g ∈ t.tests, g.U ⊆ H ∧ g.L ⊆ H

variable {H : Finset α} {t u : Form α}

theorem alternative_spec {c : Component α} (h : u ∈ alternatives H c) :
    Supported H u ∧ u.factors.length = labels c := by
  cases c <;> simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at h
  · rcases h with rfl|rfl <;> refine ⟨⟨?_,by simp⟩,rfl⟩ <;>
      simp [predSet,succSet,filter_subset]
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨⟨?_,?_⟩,rfl⟩ <;>
      simp [predSet,succSet,filter_subset]

omit [PartialOrder α] [DecidableLT α] in
theorem Supported.mul (a : Supported H t) (b : Supported H u) : Supported H (product t u) := by
  constructor
  · intro e he
    exact (List.mem_append.mp he).elim (a.endpoints e) (b.endpoints e)
  · intro g hg
    exact (List.mem_append.mp hg).elim (a.gates g) (b.gates g)

theorem generate_spec {cs : List (Component α)} (a : Supported H t) (h : u ∈ generate H cs t) :
    Supported H u ∧ u.factors.length = t.factors.length + (cs.map labels).sum := by
  induction cs generalizing t with
  | nil =>
    obtain rfl := List.mem_singleton.mp h
    exact ⟨a,rfl⟩
  | cons c cs ih =>
    obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp h
    obtain ⟨b,e⟩ := alternative_spec hv
    obtain ⟨s,r⟩ := ih (a.mul b) h
    exact ⟨s,by rw [r,product,List.length_append,e,List.map_cons,List.sum_cons,Nat.add_assoc]⟩

variable [DecidableEq α]

def stream (xs : List α) (H : Finset α) (n : ℕ) : List (Component α) → Form α → ℤ
  | [], t => termValue xs H n t
  | c::cs, t => ((alternatives H c).map fun u => stream xs H n cs (product t u)).sum

theorem stream_eq (xs : List α) (H : Finset α) (n : ℕ) (cs : List (Component α)) (t : Form α) :
    stream xs H n cs t = compute xs H n (generate H cs t) := by
  induction cs generalizing t with
  | nil => simp [stream,compute,generate]
  | cons c cs ih =>
    rw [stream,compute,generate,sum_flat]
    simp only [ih,compute]

theorem stream_recovery {xs : List α} (hn : xs.Nodup) (hh : H ⊆ xs.toFinset)
    (cs : List (Component α)) {count : ℕ} :
    let n := H.card + (cs.map labels).sum
    let F := families H (generate H cs initial)
    (n.factorial : ℚ) * pathSum F = 2^cs.length * (count : ℚ) →
    ((n.factorial : ℤ) * stream xs H n cs initial) /
      (2^cs.length * (n.factorial : ℤ)^H.card) = (count : ℤ) := by
  intro n F vol
  rw [stream_eq]
  apply computed_recovery hn hh _ vol
  intro u hu
  have e := (generate_spec (t := initial) ⟨by simp [initial],by simp [initial]⟩ hu).2
  simp [e,n,initial]

end PolyspacePoset.Volume
