import MathProofs.CompressedJump.Phase
import MathProofs.CompressedJump.Depth

/-! # Exact flat codes for the unchanged GreedLex order -/
namespace CompressedJump.Scheduler
open Batch Priority

variable {α : Type*}

def Separated (k : Keys α) := ∀ a b, k.tie a b → k.tie b a → a = b

/-- Outside the actual overlap of two chains, the table may compare
unused labels. Remove any spurious two-way comparisons there. -/
def strict (k : Keys α) : Keys α :=
  ⟨k.bottom,fun a b => k.tie a b ∧ (k.tie b a → a = b)⟩

theorem separated (k : Keys α) : Separated (strict k) :=
  fun _ _ x y => x.2 y.1

variable [PartialOrder α] [DecidableEq α] [DecidableLE α]
    {w : List α} {r : Label α → Nat} {sig : Label α → List Nat} {h : α → Nat}

omit [DecidableLE α] in
theorem strict_leads (s : Sequential r (number w) sig) {v : List α} (sub : v.Sublist w)
    {a b : α} (ma : Active (inventory v) a) (mb : Active (inventory v) b)
    (l : Leads (keys h r) (inventory v) a b) :
    Leads (strict (keys h r)) (inventory v) a b := by
  rcases l with lt | ⟨eq,tie⟩
  · exact .inl lt
  refine .inr ⟨eq,tie,fun rev => ?_⟩
  have pa := ma.1
  have pb := mb.1
  change (h b : Int) + (v.count b : Int) = (h a : Int) + (v.count a : Int) at eq
  unfold inventory at pa pb
  let i := v.count a - 1
  let j := v.count b - 1
  have ai : i < w.count a := by have := sub.count_le a; unfold i; omega
  have bj : j < w.count b := by have := sub.count_le b; unfold j; omega
  have depth : h a + i = h b + j := by unfold i j; omega
  have one := (same_depth s ai bj depth).mp tie
  have two := (same_depth s bj ai depth.symm).mp rev
  exact (label_eq.mp (s.inj _ ((mem_number _ _ _).mpr bj) _
    ((mem_number _ _ _).mpr ai) (le_antisymm one two))).1

theorem strict_run (s : Sequential r (number w) sig) {p : Option α} {v : List α}
    (sub : v.Sublist w) (g : Run (keys h r) p (inventory v) v) :
    Run (strict (keys h r)) p (inventory v) v := by
  induction v generalizing p with
  | nil => trivial
  | cons x v ih =>
    rw [Run,debit] at g ⊢
    refine ⟨⟨g.1.1,fun b hb => ?_⟩,ih ((List.sublist_cons_self x _).trans sub) g.2⟩
    exact (g.1.2 b hb).imp_right (fun t => ⟨t.1,strict_leads s sub g.1.1 hb t.2⟩)

/-- Every sequential labelling, with any consistent tie order, has this
property. No optimization or reordering is used in the conclusion. -/
theorem exact_code [DecidableLE (Label α)] (ok : Legal w)
    (s : Sequential r (number w) sig) (g : Greedy r none (number w))
    (q : Nat) (sz : w.dedup.length ≤ q) :
    ∃ c : Code α, decode c = w ∧ Narrow (2*q) c ∧ c.length ≤ (4*q+10)*q := by
  obtain ⟨h,o⟩ := exists_offsets _ ok
  have run := (run_iff s o.depth _ (.refl _) ok none (by simp)).mpr g
  obtain ⟨c,e,hc,lc⟩ := pack_run (separated _) (strict_run s (.refl _) run) q sz
  exact ⟨c,e,hc,lc.trans (Nat.mul_le_mul_left _ sz)⟩

end CompressedJump.Scheduler
