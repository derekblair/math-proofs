import MathProofs.DyadicRank.TemplateSize
import MathProofs.DyadicRank.WalkLayout

/-! Logical record counts for retaining the ordered jobs and reading
the template. A loop reads its header once and an image per iteration.
All instruction records, including loads and loop additions, are read. -/
namespace DyadicRank.Sieve.Pinned.Discovery.Template
open Route (Input)
variable {n p : ℕ}

def imageTotal (js : List (Parcel n)) := (js.map fun j => j.2.size).sum
def jobSpace (js : List (Parcel n)) := js.length + imageTotal js

/-- Compute the allowance from lengths alone. Pricing the instructions
does not run an additional scan through the arrays. -/
def instructions (code : List (Block p)) (js : List (Parcel n)) :=
  code.length*js.length + slope code*imageTotal js

def reads (code : List (Block p)) (js : List (Parcel n)) :=
  js.length + instructions code js + loops code * jobSpace js

theorem instructions_eq (code : List (Block p)) (js : List (Parcel n)) :
    instructions code js = (js.map fun j => stream count code j 0).sum := by
  unfold instructions imageTotal
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.length_cons,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
      stream_count,← ih,Nat.mul_succ,Nat.mul_add]
    omega

theorem reads_le (code : List (Block p)) (js : List (Parcel n)) :
    reads code js ≤ js.length + 2*instructions code js := by
  obtain ⟨hl,hr⟩ := loops_le code
  have h := Nat.add_le_add (Nat.mul_le_mul_right js.length hl)
    (Nat.mul_le_mul_right (imageTotal js) hr)
  rw [reads,jobSpace,Nat.mul_add,instructions]
  omega

theorem jobSpace_turn (js : List (Job n)) : jobSpace (js.map turn) =
    js.length + (js.map fun j => j.2.length).sum := by
  simp only [jobSpace,imageTotal,List.length_map,List.map_map,Function.comp_def,turn,
    reversePush_size]

theorem instructions_turn (p : ℕ) (js : List (Job n)) :
    instructions (program p) (js.map turn) = ((trees p js).map Tape.Formula.size).sum := by
  simp only [instructions_eq,trees,List.map_map,Function.comp_def,program_eq,visit_count,zero_add]

end DyadicRank.Sieve.Pinned.Discovery.Template

noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery
open Template
open Route (Input)
variable {n p : ℕ} {N : Input n} {js : List (Job n)}

/-- At arity zero no stored images are needed, even if many exist. -/
def payloadSize (N : Input n) (p : ℕ) :=
  if p = 0 then (eligible N p).card else volume N p

theorem Covers.space_eq (h : Covers N p js) : jobSpace (js.map turn) = payloadSize N p := by
  rw [jobSpace_turn,h.count,payloadSize]
  by_cases hp : p = 0
  · rw [ite_eq_left hp]
    have he : (js.map fun j => j.2.length).sum = ∑ _t ∈ eligible N p, (0 : ℕ) := by
      refine h.sum _ _ ?_
      intro j hj
      have hz := (h.data j hj).2
      rw [ite_eq_left hp] at hz
      rw [hz,List.length_nil]
    rw [he,Finset.sum_const_zero,add_zero]
  · rw [ite_eq_right hp,h.image_count (Nat.pos_of_ne_zero hp),volume,
      Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,mul_one,add_comm]

theorem Covers.instructions (h : Covers N p js) :
    Template.instructions (program p) (js.map turn) = steps N p := by
  rw [instructions_turn]
  exact h.fold Tape.Formula.size (fun _ _ e => e.length)

theorem Covers.reads (h : Covers N p js) :
    Template.reads (program p) (js.map turn) =
      (eligible N p).card + steps N p + loops (program p)*payloadSize N p := by
  rw [Template.reads,List.length_map,h.count,h.instructions,h.space_eq]

theorem Covers.reads_le (h : Covers N p js) :
    Template.reads (program p) (js.map turn) ≤ (eligible N p).card + 2*steps N p := by
  have ht := Template.reads_le (program p) (js.map turn)
  rw [List.length_map,h.count,h.instructions] at ht
  exact ht

theorem resident_le (N : Input n) {p : ℕ} (hp : 0 < p) :
    records (program p) + jobSpace ((discover N p).1.map turn) ≤
      3*coefficient p + 2*walks N := by
  rw [(discover_spec N p).space_eq,payloadSize,ite_eq_right hp.ne']
  exact Nat.add_le_add ((Nat.le_add_right _ 2).trans (records_le p)) (volume_degree N hp)

end DyadicRank.Sieve.Pinned.Discovery
