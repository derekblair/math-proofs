import MathProofs.Erdos151.RamseyFullSideBudget
import MathProofs.Erdos151.RamseyFullSideHall
import MathProofs.Erdos151.RamseyFullSideDeletion
import MathProofs.Erdos151.RamseyFullSideFound

/-! Three full groups need at least twenty contacts with the five
blanks if their union with the blanks has independence number at most
five. Order the groups so that the possible seventh contact is last. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.FullSide

variable {A : SimpleGraph Point} {D P Q R : Finset Point}

private theorem cost (five : D.card = 5) (dp : Disjoint D P) (size : P.card = 4)
    (small : Thin A (D ∪ P) 4) (ip : Independent A P) : 6 ≤ links A D P := by
  have := small.into_maximum size ip dp
  unfold links
  omega

private theorem ordered {F : Frame A D} {g h k : List ℕ}
    (l : Layout F P g) (m : Layout F Q h) (n : Layout F R k)
    (cap : Thin A (D ∪ P ∪ Q ∪ R) 5)
    (dp : Disjoint D P) (dq : Disjoint D Q) (dr : Disjoint D R)
    (pq : Disjoint P Q) (pr : Disjoint P R) (qr : Disjoint Q R)
    (ip : Independent A P) (iq : Independent A Q) (ir : Independent A R)
    (a : g ∈ profiles 6) (b : h ∈ profiles 6) (c : k ∈ profiles 6 ∨ k ∈ profiles 7) :
    False := by
  rcases reject a b c with bad|bad|bad
  · exact no_deletion l m n cap dp dq dr pq pr qr bad
  · exact no_found l m n cap dp dq dr pq pr qr ip iq bad
  have flip : Thin A (D ∪ P ∪ R ∪ Q) 5 := by
    rwa [union_assoc (D ∪ P) R Q,union_comm R Q,← union_assoc]
  exact no_found l n m flip dp dr dq pr pq qr.symm ip ir bad

theorem obstruction : Obstruction := by
  intro A D P Q R thin five four dp dq dr pq pr qr sp sq sr hp hq hr ip iq ir cap budget
  obtain ⟨F⟩ := frame thin five four
  obtain ⟨g,cg,⟨l⟩⟩ := layout F hp sp
  obtain ⟨h,ch,⟨m⟩⟩ := layout F hq sq
  obtain ⟨k,ck,⟨n⟩⟩ := layout F hr sr
  have a := l.profile cg hp dp ip sp
  have b := m.profile ch hq dq iq sq
  have c := n.profile ck hr dr ir sr
  have lp := cost five dp sp hp ip
  have lq := cost five dq sq hq iq
  have lr := cost five dr sr hr ir
  by_cases x : links A D P = 6
  · rw [x] at a
    by_cases y : links A D Q = 6
    · rw [y] at b
      apply ordered l m n cap dp dq dr pq pr qr ip iq ir a b
      rcases (show links A D R = 6 ∨ links A D R = 7 by omega) with eq|eq
      · rw [eq] at c
        exact .inl c
      rw [eq] at c
      exact .inr c
    rw [show links A D Q = 7 by omega] at b
    rw [show links A D R = 6 by omega] at c
    have flip : Thin A (D ∪ P ∪ R ∪ Q) 5 := by
      rwa [union_assoc (D ∪ P) R Q,union_comm R Q,← union_assoc]
    exact ordered l n m flip dp dr dq pr pq qr.symm ip ir iq a c (.inr b)
  rw [show links A D P = 7 by omega] at a
  rw [show links A D Q = 6 by omega] at b
  rw [show links A D R = 6 by omega] at c
  have rot : Thin A (D ∪ Q ∪ R ∪ P) 5 := by
    rwa [union_assoc D Q R,union_assoc D (Q ∪ R) P,union_comm (Q ∪ R) P,
      ← union_assoc D P (Q ∪ R),← union_assoc]
  exact ordered m n l rot dq dr dp qr pq.symm pr.symm iq ir ip b c (.inr a)

end Erdos151.MarkSums.FullSide
