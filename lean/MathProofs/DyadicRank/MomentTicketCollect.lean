import MathProofs.DyadicRank.MomentTicketSlot

/-! Coalesce the records that actually came back from the slot.
The accumulator is a logical set. The prefix is reused on duplicates. -/
noncomputable section
namespace DyadicRank.MomentTicket
open MomentWire (Cells)
open MomentReuse (Keeps)
open MomentTwin (Plan)
open Route (Input)
variable {n : ℕ}

def collect : List (Ticket n) → Finset (Ticket n) → Cells → Finset (Ticket n) × Cells × ℕ
  | [], A, s => (A,s,0)
  | z :: zs, A, s =>
    let t := send z s
    let B := match t.1 with
      | some u => insert u A
      | none => A
    let y := collect zs B t.2.1
    (y.1,y.2.1,t.2.2+y.2.2)

theorem collect_spec (xs : List (Ticket n)) (A : Finset (Ticket n)) {s : Cells}
    (hs : slot n ≤ s.length) :
    let y := collect xs A s
    y.1 = xs.toFinset ∪ A ∧ Keeps (slot n) s y.2.1 ∧ y.2.2 = xs.length*(6*slot n) := by
  induction xs generalizing A s with
  | nil =>
    simp only [collect,List.toFinset_nil,Finset.empty_union,List.length_nil,Nat.zero_mul]
    exact ⟨trivial,Keeps.refl _ _,trivial⟩
  | cons z zs ih =>
    obtain ⟨he,hk,hc⟩ := send_spec z hs
    obtain ⟨ha,ht,hm⟩ := ih (insert z A) (s := (send z s).2.1) (hs.trans_eq hk.size.symm)
    simp only [collect,he]
    refine ⟨ha.trans ?_,hk.step ht,?_⟩
    · ext x
      simp only [Finset.mem_union,Finset.mem_insert,List.mem_toFinset,List.mem_cons]
      tauto
    · rw [hc,hm,List.length_cons,Nat.succ_mul zs.length,Nat.add_comm]

def build (P : Plan n) (N : Input n) (s : Cells) := collect (emit P N) ∅ s

theorem build_spec (P : Plan n) (N : Input n) {s : Cells} (hs : slot n ≤ s.length) :
    let y := build P N s
    y.1 = tickets P N ∧ Keeps (slot n) s y.2.1 ∧ y.2.2 = issues P N*(6*slot n) := by
  have h := collect_spec (emit P N) ∅ hs
  simpa only [build,emit_toFinset,Finset.union_empty,emit_length] using h

end DyadicRank.MomentTicket
