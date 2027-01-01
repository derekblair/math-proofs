import MathProofs.DyadicRank.StoredBitDelivery

/-! Combine the live answers of a common prefix by issuing one affine
record per call. The new records are in reverse execution order. A
source may recur, even as the initial accumulator. -/
namespace DyadicRank.StoredBit.Mix
open Heap StoredUniform

variable {q : ℕ}

def held (j : Job q) := live j.base j.val j.inputs j.code

def value (j : Job q) := (emit j.base j.val j.code).val

def mark (j : Job q) (i : ℕ) :=
  tangent j.base j.val (fun x => if x = i then j.val x else 0) j.code

def step (j : Job q) (y : ℕ) (c : ZMod q) : Job q :=
  let a : Op (ZMod q) := ⟨0, j.out, y, some c⟩
  { j with code := a :: j.code, out := dest a (emit j.base j.val j.code) }

theorem step_legal {j : Job q} {y : ℕ} (h : j.legal) (hy : y ∈ held j) (c : ZMod q) :
    (step j y c).legal := by
  exact ⟨⟨h.1, h.2, hy⟩, Finset.mem_insert_self _ _⟩

theorem step_old {j : Job q} {x : ℕ} (h : j.legal) (hx : x ∈ held j)
    (y : ℕ) (c : ZMod q) (i : ℕ) :
    x ∈ held (step j y c) ∧ value (step j y c) x = value j x ∧
      mark (step j y c) i x = mark j i x := by
  have ne : x ≠ (step j y c).out :=
    fun e => fresh h.1 ⟨0, j.out, y, some c⟩ (show (step j y c).out ∈ held j from e ▸ hx)
  exact ⟨Finset.mem_insert_of_mem hx, Function.update_of_ne ne _ _,
    Function.update_of_ne ne _ _⟩

theorem step_out (j : Job q) (y : ℕ) (c : ZMod q) (i : ℕ) :
    value (step j y c) (step j y c).out = value j j.out + c * value j y ∧
      (step j y c).marked i = j.marked i + c * mark j i y := by
  constructor
  · simp [value, step, emit, push, result]
  · simp [step, Job.marked, tangent, differential, gains, record, mark, mul_comm]

theorem step_cost (j : Job q) (y : ℕ) (c : ZMod q) :
    (step j y c).endPos = j.endPos + 6 ∧ (step j y c).charge = j.charge + 17 := by
  constructor
  · simp only [step, Job.endPos, emit, push, dest]
  · unfold Job.charge traffic
    rw [(backward_spec _ _ _ _).2, (backward_spec j.base j.val j.code j.out).2]
    simp only [step, List.length_cons, records, products, record, weight]
    omega

variable {α : Type} (j : Job q) (src : α → ℕ) (coeff : α → ZMod q)

def combine : List α → Job q
  | [] => j
  | a :: as => step (combine as) (src a) (coeff a)

theorem combine_inputs (as : List α) : (combine j src coeff as).inputs = j.inputs := by
  induction as with
  | nil => rfl
  | cons a as ih => exact ih

theorem combine_cost (as : List α) :
    (combine j src coeff as).endPos = j.endPos + 6 * as.length ∧
    (combine j src coeff as).charge = j.charge + 17 * as.length := by
  induction as with
  | nil => simp [combine]
  | cons a as ih =>
    obtain ⟨he, ht⟩ := step_cost (combine j src coeff as) (src a) (coeff a)
    rw [combine, he, ht, List.length_cons, ih.1, ih.2]
    constructor <;> omega

theorem combine_spec (i : ℕ) (as : List α) (hj : j.legal) (hs : ∀ a ∈ as, src a ∈ held j) :
    let z := combine j src coeff as
    z.legal ∧
    (∀ x ∈ held j, x ∈ held z ∧ value z x = value j x ∧ mark z i x = mark j i x) ∧
    value z z.out = value j j.out + (as.map fun a => coeff a * value j (src a)).sum ∧
    z.marked i = j.marked i + (as.map fun a => coeff a * mark j i (src a)).sum := by
  induction as with
  | nil => simp [combine, hj]
  | cons a as ih =>
    obtain ⟨hl, ho, hv, hd⟩ := ih fun x hx => hs x (List.mem_cons_of_mem _ hx)
    obtain ⟨hy, h₁, h₂⟩ := ho _ (hs a List.mem_cons_self)
    obtain ⟨h₃, h₄⟩ := step_out (combine j src coeff as) (src a) (coeff a) i
    simp only [combine, List.map_cons, List.sum_cons, h₃, h₄, hv, hd, h₁, h₂]
    refine ⟨step_legal hl hy _, ?_, by ring, by ring⟩
    intro x hx
    obtain ⟨hm, hxv, hxd⟩ := ho _ hx
    obtain ⟨hm', hxv', hxd'⟩ := step_old hl hm (src a) (coeff a) i
    exact ⟨hm', hxv'.trans hxv, hxd'.trans hxd⟩

end DyadicRank.StoredBit.Mix
