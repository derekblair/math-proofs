import MathProofs.CompressedJump.Words

/-! # Unconditional elementary operation and output bounds -/
namespace CompressedJump.Scheduler.Fast.RAM
open Batch Bulk
variable {α β : Type*}

open Plan Op

open Priority
attribute [local instance] Scheduler.labelLE
variable [PartialOrder α] [DecidableEq α] (types : List α) (L : α → Nat)

/-- A graph input supplies both indexed order tests after preprocessing.
The presentation and enumeration proofs are erased. -/
def fromGraph (e : α → α → Bool) (all : ∀ a, a ∈ types) (graph : Presents e) :
    Job (Code α × Nat) :=
  let o := orders types e
  let le : DecidableLE α := fun a b =>
    decidable_of_iff (o.val.le a b = true) (order_spec all graph a b).2.1
  let lt : DecidableLT α := fun a b =>
    decidable_of_iff (o.val.lt a b = true) (order_spec all graph a b).1
  let j := @compute α _ _ le lt types L
  ⟨j.val,o.plan ▷ j.plan⟩

variable [DecidableLE α] [DecidableLT α]

/-- All sizes and work are for the returned code and its numeric
score. The decoded word and rank certificates are specifications. -/
structure Result (out : Code α × Nat) : Prop where
  small : Small types.length (total types L) out.1
  fit : Fits L (decode out.1)
  score : out.2 = scan none out.1
  literal : ∃ ρ sig, Sequential ρ (number (decode out.1)) sig ∧
    ByIndex types ρ (decode out.1) ∧ Greedy ρ none (number (decode out.1))
  maximum : ∀ v, Fits L v → jumps v ≤ out.2
  preprocessing : TableRange types L (total types L)
  scheduler : AllStages types (prepare types L) types.length none (fun a => L a)
  totalScore : out.2 ≤ total types L
  scoring : ∀ b w n d, out.1 = b ++ (w,n+1) :: d → ∀ x,
    CompressedJump.score x w + n * CompressedJump.score (last x w) w +
      scan (last x w) d ≤ total types L
  words : slots types.length + budget types.length + ticks types.length +
    types.length*types.length + 4*total types L + 4 < 2^wordBits (total types L)
  encoding : payload types.length (total types L) out.1 ≤
    (2*types.length+1)*budget types.length*logSteps (2*types.length) +
      budget types.length*logSteps (total types L)

theorem elementary (nd : types.Nodup) (all : ∀ a, a ∈ types) (pos : ∀ a, 0 < L a) :
    let j := compute types L
    Result types L j.val ∧ j.work ≤ 10000 * (cube types.length * logSteps types.length) := by
  refine ⟨?_,compute_cost types L⟩
  rw [compute_val]
  obtain ⟨small,fit,greedy,best⟩ := maximizing types L nd all pos
  have len : (decode (direct types L)).length = total types L := by
    rw [total_eq]
    exact (List.perm_iff_count.mpr fun a => by
      rw [fit.2,inflate_count,nd.count_of_mem (all a),Nat.one_mul]).length_eq
  have scores := score_ranges len.le none
  have prep := table_range types L nd all pos
  exact ⟨small,fit,rfl,greedy,best,prep,compute_ranges types L nd all pos,
    scores.1,scores.2,word_bound prep.q,payload_bound small⟩

theorem graph_elementary (nd : types.Nodup) (all : ∀ a, a ∈ types) (pos : ∀ a, 0 < L a)
    (e : α → α → Bool) (graph : Presents e) :
    let j := fromGraph types L e all graph
    Result types L j.val ∧ j.work ≤ slots types.length := by
  rename_i le₀ lt₀
  obtain ⟨ok,b⟩ := elementary types L nd all pos
  let le : DecidableLE α := fun a b =>
    decidable_of_iff ((orders types e).val.le a b = true) (order_spec all graph a b).2.1
  let lt : DecidableLT α := fun a b =>
    decidable_of_iff ((orders types e).val.lt a b = true) (order_spec all graph a b).1
  have eq : @compute α _ _ le lt types L = @compute α _ _ le₀ lt₀ types L := by
    rw [show le = le₀ from Subsingleton.elim ..,
      show lt = lt₀ from Subsingleton.elim ..]
  dsimp only [fromGraph]
  rw [eq]
  exact ⟨ok,Nat.add_le_add (closure_cost _) b⟩

end CompressedJump.Scheduler.Fast.RAM
