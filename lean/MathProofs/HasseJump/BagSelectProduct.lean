import MathProofs.HasseJump.BagSelectState

/-! # Weighted join at a guide edge

The test function is arbitrary. In particular the equality holds for a
single requested row, even if no compatible assignment produces it.
-/

namespace HasseJump.Frontier.Detour.Select.Colour
open Finset Mass

variable {n : ℕ} {G H : Graph n} {V W U C A B : Area n} {p : Query n}
    {s t : Mass.Table (State n)}

def Counts (G : Graph n) (V A U C : Area n) (p : Query n) (s : Mass.Table (State n)) : Prop :=
  ∀ f : State n → ℕ, eval s f = ∑ z ∈ cube V, f (summary G V A U C p z)

def start (G : Graph n) (A U C : Area n) (p : Query n) :=
  collect (cube A) (summary G A A U C p) (fun _ => 1)

theorem start_counts : Counts G A A U C p (start G A U C p) := by
  intro f
  simp only [start,eval_collect,one_mul]

def attach (A B : Area n) (s t : Mass.Table (State n)) :=
  combine s t (agree A B) (merge A B)

theorem Counts.attach (cs : Counts G V A U C p s) (ct : Counts H W B U C p t)
    (g : Supported G V) (h : Supported H W)
    (av : A ⊆ V) (bw : B ⊆ W) (left : V ∩ W ⊆ A) (right : V ∩ W ⊆ B) :
    Counts (edgeOr G H) (V ∪ W) A U C p (attach A B s t) := by
  intro f
  rw [Colour.attach,eval_combine,cs _]
  simp only [ct _,agree_iff av bw left right]
  rw [sum_cube V W (fun x y => f (merge A B (summary G V A U C p x)
    (summary H W B U C p y)))]
  exact sum_congr rfl fun z _ => congrArg f (merge_summary g h av bw left right)

theorem Counts.mass (cs : Counts G V A U C p s) :
    (∑ r ∈ s, r.2) = 8^V.card := by
  have eq := cs (fun _ => 1)
  simpa only [eval,mul_one,sum_const,nsmul_eq_mul,Nat.cast_id,cube,card_product,card_powerset,
    ← mul_pow,show 2*(2*2) = (8 : ℕ) from rfl] using eq

theorem Counts.weight (cs : Counts G V A U C p s) {r : State n × ℕ} (m : r ∈ s) :
    r.2 ≤ 8^V.card := by
  rw [← cs.mass]
  exact single_le_sum (f := fun q => q.2) (fun _ _ => Nat.zero_le _) m

end HasseJump.Frontier.Detour.Select.Colour
