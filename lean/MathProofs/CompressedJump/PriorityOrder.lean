import MathProofs.CompressedJump.Produce
import MathProofs.CompressedJump.Terminal

/-! # Comparators for a direct GreedLex schedule -/
namespace CompressedJump.Scheduler.Fast
open Batch Priority Bulk
variable {α : Type*}

/-- Fixed quotient data. The rank function in the proof of consistency
is never read by the algorithm. -/
structure Data (α : Type*) where
  h : α → Nat
  tie : α → α → Bool
  L : α → Nat
  N : Nat

def Data.key (s : Data α) := table s.h s.tie
def value (s : Data α) (r : α → Int) := heightsAt s.key r

structure Correct (s : Data α) : Prop where
  sep : Separated s.key
  limits : ∀ a, s.h a + s.L a ≤ s.N
  ordered : ∀ (r : α → Int), (∀ a, r a ≤ s.L a) →
    ∃ g : α → Nat, ∀ a b, 0 < r a → 0 < r b → value s r a = value s r b →
      (s.tie a b = true ↔ g a ≤ g b)

variable {s : Data α} {r : α → Int} {A T : List α} {H : Int} {x y : α}

theorem correct_reference [PartialOrder α] [DecidableEq α]
    {h L : α → Nat} {N : Nat} {w : List α} {ρ : Label α → Nat} {sig : Label α → List Nat}
    (fit : Fits L w) (seq : Sequential ρ (number w) sig) (limit : ∀ a, h a + L a ≤ N) :
    Correct (Data.mk h (fun a b => reference L h ρ (a,b)) L N) := by
  refine ⟨separated seq fit.2,limit,?_⟩
  intro r bound
  refine ⟨fun a => ρ (label a ((r a).toNat - 1)),?_⟩
  intro a b pa pb eq
  change (h a : Int) + r a = (h b : Int) + r b at eq
  change ∀ a, r a ≤ L a at bound
  have := bound a
  have := bound b
  have ia : (r a).toNat - 1 < w.count a := by rw [fit.2];omega
  have ib : (r b).toNat - 1 < w.count b := by rw [fit.2];omega
  rw [← same_depth seq ib ia (h := h) (by omega)]
  simp only [reference,decide_eq_true_eq,keys]
  exact ⟨fun h => h.2.2,fun h => ⟨by omega,by omega,h⟩⟩

def compareHeight (s : Data α) (r : α → Int) (a b : α) :=
  decide (value s r a < value s r b) ||
    ((value s r a == value s r b) && s.tie a b)

theorem height_iff (a b : α) :
    compareHeight s r a b = true ↔ Leads s.key r b a := by
  simp only [compareHeight,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  rfl

theorem unique (ok : Correct s) (ab : Leads s.key r x y) (ba : Leads s.key r y x) :
    x = y := by
  rcases ab with l | ⟨e,t⟩ <;> rcases ba with l' | ⟨e',t'⟩ <;> try omega
  exact ok.sep _ _ t' t

/-- A tournament needs only the existence of a unique winner. -/
theorem winner_eq {c : α → α → Bool} (m : x ∈ A)
    (wins : ∀ a ∈ A, c a x = true)
    (strict : ∀ a ∈ A, c x a = true → a = x) : best c A = some x := by
  have mem (l : List α) (b) (e : best c l = some b) : b ∈ l := by
    induction l generalizing b with
    | nil => contradiction
    | cons a v ih =>
      rw [best] at e
      cases h : best c v with
      | none => simp [h] at e; simp [e]
      | some y =>
        have my := ih _ h
        simp only [h] at e
        split at e
        · cases e; exact List.mem_cons_of_mem _ my
        · cases e; simp
  induction A with
  | nil => contradiction
  | cons a v ih =>
    rw [best]
    rcases List.mem_cons.mp m with rfl | m
    · cases e : best c v with
      | none => rfl
      | some y =>
        dsimp only
        split
        · next h => rw [strict _ (List.mem_cons_of_mem _ (mem v _ e)) h]
        · rfl
    · rw [ih m (fun b mb => wins _ (List.mem_cons_of_mem _ mb))
        (fun b mb => strict _ (List.mem_cons_of_mem _ mb))]
      simp [wins a (by simp)]

variable [DecidableEq α]

def next (s : Data α) (A : List α) (r : α → Int) (x : α) :=
  best (compareHeight s r) (A.erase x)

theorem next_eq (ok : Correct s) (nd : A.Nodup)
    (pick : Pick s.key.tie A (some x) (value s r) y) :
    next s A r x = some y := by
  have yx : y ≠ x := fun e => pick.2.1 (by rw [e])
  have win (a) (ma : a ∈ A.erase x) : Leads s.key r y a :=
    pick.2.2 _ (List.mem_of_mem_erase ma) (fun e => nd.not_mem_erase
      ((Option.some.inj e).symm ▸ ma))
  exact winner_eq ((List.mem_erase_of_ne yx).mpr pick.1)
    (fun a ma => (height_iff _ _).mpr (win a ma))
    (fun a ma c => unique ok ((height_iff _ _).mp c) (win a ma))

end CompressedJump.Scheduler.Fast
