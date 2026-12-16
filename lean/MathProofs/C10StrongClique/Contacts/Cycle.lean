import MathProofs.C10StrongClique.Contacts.Reach

/-! Check a ten-cycle using two distinct exterior neighbors. Its contacts
with the support are consequences of strength, independently at each root. -/

namespace C10Profile.Contacts
open Ports Finset

variable {n d : ℕ} {l : Rel n} {s : Data n} {x y : P n}

/-- The two extra labels stand for the exterior neighbors of x and y. -/
abbrev Label (n : ℕ) := Option (Option (P n))

def label (w : ℕ) (i : Fin 10) : Label n :=
  let k := (w / 32^i.val) % 32
  if k = 0 then none else if k = 1 then some none else
    some (some ⟨(k-2) % (2*(n+5)), Nat.mod_lt _ (by omega)⟩)

def step (d : ℕ) (l : Rel n) (s : Data n) (x y : P n) (a : Claim n) :
    Label n → Label n → Bool
  | none, some (some i) | some (some i), none => decide (i = dest a ∧ Forced d l s x a)
  | some none, some (some i) | some (some i), some none => decide (i = dest a ∧ Forced d l s y a)
  | some (some i), some (some j) => l i j
  | _, _ => false

abbrev Circuit (n : ℕ) := ℕ × List (Claim n)

def Ring (d : ℕ) (l : Rel n) (s : Data n) (x y : P n) (t : Circuit n) :=
  (∀ i j, label (n := n) t.1 i = label t.1 j → i = j) ∧
    ∀ i, step d l s x y t.2[i.val]! (label t.1 i) (label t.1 (i+1)) = true

instance (t : Circuit n) : Decidable (Ring d l s x y t) := by unfold Ring; infer_instance

open scoped Classical

variable {V : Type} [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj]
  [DecidableRel H.Adj] {c : P n ↪ V} {z w : V}

def point (c : P n ↪ V) (z w : V) : Label n → V
  | none => z
  | some none => w
  | some (some i) => c i

theorem same (ctx : Context G H c d l s) (hz : z ∈ ext H c x) (hw : w ∈ ext H c y)
    {t : Circuit n} (ok : Ring d l s x y t) : z = w := by
  by_contra ne
  have oz := (mem_filter.mp hz).2
  have ow := (mem_filter.mp hw).2
  have inj : Function.Injective (point c z w) := by
    rintro (_|(_|i)) (_|(_|j)) h
    · rfl
    · exact (ne h).elim
    · exact (oz _ h).elim
    · exact (ne h.symm).elim
    · rfl
    · exact (ow _ h).elim
    · exact (oz _ h.symm).elim
    · exact (ow _ h.symm).elim
    · exact congrArg (fun a => some (some a)) (c.injective h)
  have link (a : Claim n) (u v : Label n) (e : step d l s x y a u v = true) :
      G.Adj (point c z w u) (point c z w v) := by
    rcases u with _|(_|i) <;> rcases v with _|(_|j) <;> simp only [step,decide_eq_true_eq,
      Bool.false_eq_true] at e
    · rw [e.1]; exact forced ctx hz e.2
    · rw [e.1]; exact forced ctx hw e.2
    · rw [e.1]; exact (forced ctx hz e.2).symm
    · rw [e.1]; exact (forced ctx hw e.2).symm
    · exact ctx.model.low _ _ e
  exact Fan.ring ctx.free (point c z w ∘ label t.1)
    (inj.comp (fun i j => ok.1 i j)) (fun i => link _ _ _ (ok.2 i))

/-- A single common exterior neighbor cannot close an eight-edge path. -/
abbrev Collision (n : ℕ) := Claim n × Claim n × ℕ

def Separate (d : ℕ) (l : Rel n) (s : Data n) (x y : P n) (b : Collision n) :=
  Forced d l s x b.1 ∧ Forced d l s y b.2.1 ∧ Path l b.2.2 8 (dest b.1) (dest b.2.1)

instance (b : Collision n) : Decidable (Separate d l s x y b) := by
  unfold Separate; infer_instance

theorem diff (ctx : Context G H c d l s) (hz : z ∈ ext H c x) (hw : w ∈ ext H c y)
    {b : Collision n} (ok : Separate d l s x y b) : z ≠ w := by
  rintro rfl
  exact path8 ctx.model ctx.free ok.2.2 (mem_filter.mp hz).2
    (forced ctx hz ok.1) (forced ctx hw ok.2.1)

/-- Distinct exterior neighbors are ruled out either by matching
augmentation or by a cycle in the required edges. -/
inductive Together (n : ℕ) where
  | pair (i : Fin (n+5))
  | ring (t : Circuit n)

def linked (d : ℕ) (l : Rel n) (s : Data n) (x y : P n) : Together n → Bool
  | .pair i => decide (x = side i false ∧ y = side i true)
  | .ring t => decide (Ring d l s x y t)

theorem linked_eq (ctx : Context G H c d l s) (hz : z ∈ ext H c x)
    (hw : w ∈ ext H c y) {t} (h : linked d l s x y t = true) : z = w := by
  cases t with
  | pair i =>
    obtain ⟨rfl,rfl⟩ := (show x = side i false ∧ y = side i true from of_decide_eq_true h)
    exact opposite ctx hz hw
  | ring r => exact same ctx hz hw (t := r) (of_decide_eq_true h)

end C10Profile.Contacts
