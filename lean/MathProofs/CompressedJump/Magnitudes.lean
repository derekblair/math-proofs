import MathProofs.CompressedJump.Produce
import MathProofs.CompressedJump.Order

/-! # Arithmetic bounds for the quotient scheduler -/
namespace CompressedJump.Scheduler
open Batch
variable {α : Type*} [PartialOrder α] [DecidableEq α] [DecidableLE α]
    {w : List α} {h : α → Nat}

def cone (a : α) (s : List α) := s.filter (fun x => decide (a ≤ x))

theorem disjoint_cones {a b : α} (lt : a < b) (s : List α) :
    s.count a + (cone b s).length ≤ (cone a s).length := by
  induction s with
  | nil => simp [cone]
  | cons x s ih =>
    simp only [cone,List.count_cons,List.filter_cons,decide_eq_true_eq,beq_iff_eq] at ih ⊢
    by_cases eq : x = a
    · subst x
      simp only [le_refl,ite_true,lt.not_ge,ite_false,List.length_cons]; omega
    by_cases bx : b ≤ x
    · simp only [eq,ite_false,bx,ite_true,lt.le.trans bx,List.length_cons]; omega
    simp only [eq,bx,ite_false]
    split <;> (try simp only [List.length_cons]) <;> omega

theorem height_fits (o : Offsets (fun a => w.count a) h w) (a : α) (ha : a ∈ w) :
    h a + w.count a ≤ (cone a w).length := by
  by_cases pos : 0 < h a
  · obtain ⟨b,hb,lt,e⟩ := o.attains a ha pos
    have cnt := List.count_pos_iff.mpr hb
    have smaller : h b < h a := by omega
    have := height_fits o b hb
    have := disjoint_cones lt w
    omega
  · have l : w.count a ≤ (cone a w).length := by
      clear o ha
      induction w with
      | nil => simp [cone]
      | cons x s ih =>
        simp only [cone,List.count_cons,List.filter_cons,decide_eq_true_eq,beq_iff_eq] at ih ⊢
        by_cases eq : x = a
        · subst x; simp; omega
        simp only [eq,ite_false]
        split <;> (try simp only [List.length_cons]) <;> omega
    omega
termination_by h a
decreasing_by exact smaller

variable [DecidableLT α]

theorem input_bounds (types : List α) (nd : types.Nodup) (all : ∀ a, a ∈ types) (L : α → Nat)
    (pos : ∀ a, 0 < L a) :
    types.length ≤ total types L ∧ ∀ a, heights types L a + L a ≤ total types L := by
  have size (s : List α) : s.length ≤ total s L := by
    induction s with
    | nil => exact le_rfl
    | cons a s ih =>
      change s.length + 1 ≤ L a + total s L
      have := pos a; omega
  refine ⟨size types,?_⟩
  classical
  obtain ⟨u,e,ok⟩ := legal_order types
  let v := inflate L u
  have full (a) : a ∈ v := by
    apply List.count_pos_iff.mp
    have p := List.count_pos_iff.mpr (all a)
    simp only [v,inflate_count,e.count_eq]
    exact Nat.mul_pos p (pos _)
  obtain ⟨g,o⟩ := exists_offsets v (inflate_legal L ok)
  intro a
  have count (b) : v.count b = types.count b * L b := by rw [inflate_count,e.count_eq]
  have := height_fits o a (full a)
  have le := List.length_filter_le (fun x => decide (a ≤ x)) v
  have len : v.length = total types L := by
    rw [total_eq]
    exact (List.perm_iff_count.mpr fun x => by rw [count,inflate_count]).length_eq
  have nd : ∀ b, v.count b = L b := by
    intro b
    rw [count,nd.count_of_mem (all b),Nat.one_mul]
  have ol : Offsets L g v := by rwa [show (fun b => v.count b) = L from funext nd] at o
  rw [heights_eq _ all _ g full ol,← nd a,← len]
  exact this.trans le

end CompressedJump.Scheduler
