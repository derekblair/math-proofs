import MathProofs.CompressedJump.Exact
import MathProofs.CompressedJump.CheckTrace

/-! # A bounded literal preview and a power-prefix decision procedure -/
namespace CompressedJump.Scheduler
open Batch
variable {α : Type*} [PartialOrder α] [DecidableLE α] [DecidableLT α] [DecidableEq α]
    {w u : List α} {p : Option α} {r : α → Int} {k : Keys α}

omit [DecidableEq α] [DecidableLT α] in
theorem forced (sep : Separated k) {a b : α} (ha : Choice k p r a) (hb : Choice k p r b) :
    a = b := by
  have x := ha.2 _ hb.1
  have y := hb.2 _ ha.1
  unfold Leads at x y
  rcases x with x | ⟨e,x | ⟨eq,t⟩⟩ <;> rcases y with y | ⟨d,y | ⟨eq2,s⟩⟩ <;> try omega
  exact sep _ _ s t

omit [DecidableLT α] in
theorem prefix_run (sep : Separated k) (hw : Run k p (inventory w) w) :
    Run k p (inventory w) u ↔ u <+: w := by
  constructor
  · intro hu
    induction u generalizing p w with
    | nil => simp
    | cons a u ih =>
      rw [Run] at hu
      cases w with
      | nil =>
        have := hu.1.1.1
        simp [inventory] at this
      | cons b w =>
        rw [Run] at hw
        have eq := forced sep hu.1 hw.1
        subst b
        rw [debit] at hw hu
        obtain ⟨v,ev⟩ := ih hw.2 hu.2
        exact ⟨v,by simp [ev]⟩
  · rintro ⟨v,ev⟩
    rw [← ev,run_append] at hw
    rw [← ev]
    exact hw.1

variable (types : List α) (h : α → Nat) (tie : α → α → Bool)

def preview : Nat → Option α → (α → Int) → List α
  | 0, _, _ => []
  | n+1, pred, counts =>
    match types.find? (choice types h tie pred counts) with
    | none => []
    | some x => x :: preview n (some x) (spend counts [x])

theorem preview_eq (all : ∀ a, a ∈ types) (sep : Separated (table h tie))
    (run : Run (table h tie) p (inventory w) w) (b : Nat) :
    preview types h tie b p (inventory w) = w.take b := by
  induction b generalizing p w with
  | zero => simp [preview]
  | succ b ih =>
    rw [preview]
    cases w with
    | nil =>
      have no : types.find? (choice types h tie p (inventory [])) = none := by
        rw [List.find?_eq_none]
        intro x _
        rw [choice_correct _ _ _ all]
        intro hx
        have := hx.1.1
        simp [inventory] at this
      rw [no]; rfl
    | cons a w =>
      rw [Run,debit] at run
      have hit : types.find? (choice types h tie p (inventory (a :: w))) = some a := by
        cases eq : types.find? (choice types h tie p (inventory (a :: w))) with
        | none =>
          exact ((List.find?_eq_none.mp eq) _ (all a)
            ((choice_correct _ _ _ all _ _ _).mpr run.1)).elim
        | some x =>
          exact congrArg some (forced sep
            ((choice_correct _ _ _ all _ _ _).mp (List.find?_some eq)) run.1)
      rw [hit]
      simp only [debit,ih run.2,List.take_succ_cons]

/-- The budget test makes the four-copy check exact even at a last
copy that empties one or more chains. -/
def accepts (pred : Option α) (counts : α → Int) (base : List α) (n : Nat) :=
  types.all (fun x => decide ((n : Int) * base.count x ≤ counts x)) &&
    checkPower types h tie pred counts base n

theorem accepts_iff (all : ∀ a, a ∈ types) (sep : Separated (table h tie))
    (run : Run (table h tie) p (inventory w) w) (base : List α) (n : Nat) :
    accepts types h tie p (inventory w) base n = true ↔ copies base n <+: w := by
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    power_correct types h tie all]
  constructor
  · rintro ⟨b,t⟩
    exact (prefix_run sep run).mp ((test_iff _ _ _ _ _ (fun x => b x (all x))).mp t)
  · intro sub
    have bound (x) : (n : Int) * base.count x ≤ inventory w x := by
      have := sub.sublist.count_le x
      rw [copies_count] at this
      unfold inventory
      exact_mod_cast this
    exact ⟨fun x _ => bound x,(test_iff _ _ _ _ _ bound).mpr ((prefix_run sep run).mpr sub)⟩

end CompressedJump.Scheduler
