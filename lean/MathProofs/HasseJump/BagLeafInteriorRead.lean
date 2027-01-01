import MathProofs.HasseJump.BagLeafInterior

/-! # Reading both input expansions from the same first derivation -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior
open Finset Slack Discovery

variable {n d : ℕ} {c : Config n} {pool : List (Cell n)}
  {v : Cell n} {t : Discovery.Tree (Cell n)}

def project (get : Cell n → Slot n) : Discovery.Tree (Cell n) → Slot n
  | .tip u => consume (get u) none none
  | .one u l => consume (get u) (project get l) none
  | .two u l r => consume (get u) (project get l) (project get r)

theorem port_follows {B S : Area n} {get : Cell n → Slot n} {x y : Cell n}
    (m : port B S get v x y = true) :
    follows (get v) (get x) (get y) = true := by
  rw [port,decide_eq_true_eq] at m
  exact m.2.2.2

theorem reads_both (b : Builds (system c pool) d v t) :
    Reads v.fst (project Cell.fst t) ∧ Reads v.snd (project Cell.snd t) := by
  induction b with
  | old _ ih => exact ih
  | tip _ rule =>
    obtain ⟨_,_,_,a,e,_⟩ := fired_test rule
    exact ⟨consume_spec (port_follows a) .off .off,
      consume_spec (port_follows e) .off .off⟩
  | one _ rule _ ih =>
    obtain ⟨_,_,_,a,e,_⟩ := fired_test rule
    exact ⟨consume_spec (port_follows a) ih.1 .off,
      consume_spec (port_follows e) ih.2 .off⟩
  | two _ rule _ _ il ir =>
    obtain ⟨_,_,_,a,e,_⟩ := fired_test rule
    exact ⟨consume_spec (port_follows a) il.1 ir.1,
      consume_spec (port_follows e) il.2 ir.2⟩

theorem blank_ready (c : Config n) : Ready c.price c.cap blank.out := by
  change (∅ : Area n).card ≤ c.cap ∧ 0 ∈ loads (c.price ∅) (c.cap-(∅ : Area n).card)
  simp [mem_loads]

theorem output_ready (b : Builds (system c pool) d v t) : Ready c.price c.cap v.out := by
  induction b with
  | old _ ih => exact ih
  | tip _ rule => exact (output_spec rule (blank_ready c) (blank_ready c)).1
  | one _ rule _ ih => exact (output_spec rule ih (blank_ready c)).1
  | two _ rule _ _ il ir => exact (output_spec rule il ir).1

theorem replay {s u : Target n} (m : v ∈ roots c pool s u) :
    Ready c.price c.cap v.out ∧
    ∃ l r, project Cell.fst ((scan c pool).read v) = some l ∧
      project Cell.snd ((scan c pool).read v) = some r ∧ Expansion s l ∧ Expansion u r := by
  obtain ⟨key,_,a,e⟩ := mem_filter.mp m
  have b : Builds (system c pool) pool.toFinset.card v ((scan c pool).read v) :=
    read_builds key
  obtain ⟨p,q⟩ := reads_both b
  rw [a] at p
  rw [e] at q
  refine ⟨output_ready b,?_⟩
  generalize project Cell.fst ((scan c pool).read v) = pl at p ⊢
  generalize project Cell.snd ((scan c pool).read v) = pr at q ⊢
  cases p with
  | on l =>
    cases q with
    | on r => exact ⟨_,_,rfl,rfl,l,r⟩

end HasseJump.Frontier.Detour.Leaf.Port.Interior
