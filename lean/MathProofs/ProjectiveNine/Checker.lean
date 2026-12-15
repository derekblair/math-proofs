import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MathProofs.ProjectiveNine.Charge

namespace ProjectiveNine

abbrev ProofRow := List (ℤ × Rule)

def combine : ProofRow → Row
  | [] => ⟨0,fun _ => 0,fun _ => 0⟩
  | (m,r)::rs =>
    let t := combine rs
    ⟨m*r.row.base+t.base,fun i => m*r.row.face i+t.face i,
      fun q => m*r.row.site q+t.site q⟩

def validate (path : List Cut) (rs : ProofRow) : Bool :=
  let t := combine rs
  rs.all (fun p => permitted path p.1 p.2) &&
  0 < t.base &&
  (List.range 18).all (fun i => 0 ≤ t.face i) &&
  Corner.palette.all (fun q => 0 ≤ t.site q)

variable {F V : Type} [Fintype F] [Fintype V]

theorem combine_nonpos {s : Survey F V} (g : Sound s) {path : List Cut}
    (a : ∀ c ∈ path, Cut.holds s c) {rs : ProofRow}
    (h : rs.all (fun p => permitted path p.1 p.2) = true) :
    s.sum (combine rs) ≤ 0 := by
  induction rs with
  | nil => simp [Survey.sum,combine]
  | cons p rs ih =>
    obtain ⟨m,r⟩ := p
    rw [List.all_cons,Bool.and_eq_true] at h
    have b := permitted_nonpos g a (r := r) (m := m) h.1
    have c := ih h.2
    have e : s.sum (combine ((m,r)::rs)) = m*s.sum r.row + s.sum (combine rs) := by
      simp only [combine,Survey.sum,Finset.sum_add_distrib,← Finset.mul_sum]
      ring
    rw [e]
    exact add_nonpos b c

theorem reject {s : Survey F V} (g : Sound s) {path : List Cut}
    (a : ∀ c ∈ path, Cut.holds s c) {rs : ProofRow}
    (h : validate path rs = true) : False := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨p,b⟩,f⟩,v⟩ := h
  have hf : 0 ≤ ∑ i, (combine rs).face (s.face i) := by
    exact Finset.sum_nonneg fun i _ =>
      of_decide_eq_true (List.all_eq_true.mp f _ (List.mem_range.mpr (g.range i)))
  have hv : 0 ≤ ∑ i, (combine rs).site (s.site i) := by
    exact Finset.sum_nonneg fun i _ =>
      of_decide_eq_true (List.all_eq_true.mp v _ (Corner.mem_palette (g.legal i)))
  exact (not_lt.mpr (combine_nonpos g a p))
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg b hf) hv)

inductive Tree where
  | leaf (rs : ProofRow)
  | fork (i k : ℕ) (l r : Tree)

def Tree.check : Tree → List Cut → Bool
  | .leaf rs, path => validate path rs
  | .fork i k l r, path =>
    l.check (.upper i k :: path) && r.check (.lower i (k+1) :: path)

theorem Tree.refute {s : Survey F V} (g : Sound s) {t : Tree} {path : List Cut}
    (a : ∀ c ∈ path, Cut.holds s c) (ht : t.check path = true) : False := by
  induction t generalizing path with
  | leaf rs => exact reject g a (rs := rs) ht
  | fork i k l r ih il =>
    rw [check,Bool.and_eq_true] at ht
    by_cases b : s.sum (weight i) ≤ k
    · apply ih _ ht.1
      intro c hc
      rcases List.mem_cons.mp hc with rfl|e
      · exact b
      · exact a c e
    · apply il _ ht.2
      intro c hc
      rcases List.mem_cons.mp hc with rfl|e
      · simp only [Cut.holds]; omega
      · exact a c e

end ProjectiveNine
