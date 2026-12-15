import MathProofs.CompressedJump.Longest

/-! # Two longest powers suffice to pass any one factor -/
namespace CompressedJump.Scheduler

variable {α : Type*} {a b u v w : List α} {B N n : Nat} {z : Factor α}

theorem rotate (a b : List α) (n : Nat) :
    b ++ copies (a ++ b) n = copies (b ++ a) n ++ b := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies,copies,← List.append_assoc,ih]
    simp only [List.append_assoc]

theorem residual (sub : v <:+ copies u n) :
    ∃ x i y, v = copies x i ++ y ∧ x.length ≤ u.length ∧ y.length ≤ u.length := by
  induction n with
  | zero =>
    have e : v = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero sub.length_le)
    exact ⟨[],0,[],e,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨s,e⟩ := sub
    rw [copies_front] at e
    rcases List.append_eq_append_iff.mp e.symm with ⟨a,_,ev⟩ | ⟨b,eu,ev⟩
    · exact ih ⟨a,ev.symm⟩
    · subst u
      exact ⟨b ++ s,n,b,ev.trans (rotate s b n),by simp; omega,by simp⟩

theorem suffix_split (sub : w <:+ a ++ b) (gt : b.length < w.length) :
    ∃ x, x <:+ a ∧ w = x ++ b := by
  obtain ⟨p,e⟩ := sub
  rcases List.append_eq_append_iff.mp e.symm with ⟨x,_,h⟩ | ⟨x,ea,ew⟩
  · exact (gt.not_ge (List.IsSuffix.length_le (show w <:+ b from ⟨x,h.symm⟩))).elim
  exact ⟨x,⟨p,ea.symm⟩,ew⟩

theorem suffix_short (sub : w <:+ a ++ b) (le : w.length ≤ b.length) : w <:+ b := by
  obtain ⟨p,e⟩ := sub
  rcases List.append_eq_append_iff.mp e.symm with ⟨x,_,h⟩ | ⟨x,_,h⟩
  · exact ⟨x,h.symm⟩
  · rw [h,List.length_append] at le
    have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [h,this]

theorem Longest.first (l : Longest B N w z) (sub : w <:+ copies u n ++ b)
    (width : u.length ≤ B) :
    w.length ≤ span z + B + b.length := by
  by_cases short : w.length ≤ b.length
  · omega
  obtain ⟨x,sx,eq⟩ := suffix_split sub (by omega)
  obtain ⟨s,i,y,e,h,hy⟩ := residual sx
  rw [e] at eq
  have start : copies s i <+: w := ⟨y ++ b,by rw [eq,List.append_assoc]⟩
  have := l.wins s i (h.trans width) start
  rw [eq,List.length_append,List.length_append,copies_length]; omega

theorem Longest.second (l : Longest B N w z) (sub : w <:+ a ++ b)
    (width : w.length ≤ B + b.length) :
    w.length ≤ span z + b.length := by
  by_cases short : w.length ≤ b.length
  · omega
  obtain ⟨x,_,eq⟩ := suffix_split sub (by omega)
  have len := congrArg List.length eq
  rw [List.length_append] at len
  have start : copies x 1 <+: w := by simpa [copies] using (show x <+: w from ⟨b,eq.symm⟩)
  have := l.wins x 1 (by omega) start
  omega

end CompressedJump.Scheduler
