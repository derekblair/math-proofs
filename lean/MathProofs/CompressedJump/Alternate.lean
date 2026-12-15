import MathProofs.CompressedJump.Pairs

/-! # Prescribed boundaries for alternating pair powers -/
namespace CompressedJump
namespace Pairs
variable {α : Type*}

/-- The whole word a, w, b has no identical neighbors. -/
def Fresh (a : α) : List α → α → Prop
  | [], b => a ≠ b
  | x :: w, b => a ≠ x ∧ Fresh x w b

theorem prepend (x y a b : α) (w : List α) (n : Nat) (ax : a ≠ x) (xy : x ≠ y)
    (h : Fresh y w b) : Fresh a (copies [x,y] (n+1) ++ w) b := by
  induction n generalizing a with
  | zero => exact ⟨ax,xy,h⟩
  | succ n ih =>
    rw [copies_front,List.append_assoc]
    exact ⟨ax,xy,ih y xy.symm⟩

theorem pair_perm (p : α × α) (n : Nat) (ps : List (α × α)) :
    (copies [p.1,p.2] n ++ letters ps).Perm (letters (List.replicate n p ++ ps)) := by
  induction n with
  | zero => exact .rfl
  | succ n ih =>
    rw [copies_front, List.append_assoc, List.replicate_succ, List.cons_append]
    exact ((ih.cons p.2).cons p.1).trans (letters_cons _ _).symm

theorem reverse_pair (x y : α) (n : Nat) : (copies [y,x] n).Perm (copies [x,y] n) := by
  induction n with
  | zero => exact .rfl
  | succ n ih => rw [copies,copies]; exact ih.append (.swap _ _ _)

theorem orient (a b x y : α) (ne : x ≠ y)
    (ok : a ≠ b ∨ (a ≠ x ∧ a ≠ y)) :
    (a ≠ x ∧ y ≠ b) ∨ (a ≠ y ∧ x ≠ b) := by
  by_cases ax : a = x
  · subst a
    exact .inr ⟨ne, ok.resolve_right (fun h => h.1 rfl)⟩
  by_cases yb : y = b
  · subst b
    exact .inr ⟨ok.elim id And.right,ne⟩
  exact .inl ⟨ax,yb⟩

/-- In the equal-boundary case the first pair avoids the common boundary.
After that one orientation always leaves two different boundaries. -/
theorem emit (L : α × α → Nat) (ps : List (α × α)) (a b : α)
    (ok : a ≠ b ∨ ∃ p t, ps = p :: t ∧ a ≠ p.1 ∧ a ≠ p.2)
    (ne : ∀ p ∈ ps, p.1 ≠ p.2) (pos : ∀ p ∈ ps, 0 < L p) :
    ∃ c : Code α, Narrow 2 c ∧ c.length = ps.length ∧ Fresh a (decode c) b ∧
      (decode c).Perm (letters (inflate L ps)) := by
  induction ps generalizing a with
  | nil =>
    have ab := ok.resolve_right (by simp)
    exact ⟨[],by simp [Narrow],rfl,ab,.rfl⟩
  | cons p ps ih =>
    have h : a ≠ b ∨ (a ≠ p.1 ∧ a ≠ p.2) := by
      rcases ok with ok | ⟨q,t,e,hq⟩
      · exact .inl ok
      · cases e; exact .inr hq
    have hp := ne p (by simp)
    have rest := fun x (hx : x ≠ b) => ih x (.inl hx)
      (fun q hq => ne q (by simp [hq])) (fun q hq => pos q (by simp [hq]))
    have eq : inflate L (p :: ps) = List.replicate (L p) p ++ inflate L ps := rfl
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (pos p (by simp)))
    rcases orient _ _ _ _ hp h with ⟨ax,yb⟩ | ⟨ay,xb⟩
    · obtain ⟨c,hc,hl,hf,ep⟩ := rest _ yb
      refine ⟨([p.1,p.2],L p) :: c,narrow_cons.mpr ⟨by simp,hc⟩,by simp [hl],?_,?_⟩
      · rw [decode_cons,hn]; exact prepend _ _ _ _ _ _ ax hp hf
      · rw [decode_cons,eq]; exact (ep.append_left _).trans (pair_perm p _ _)
    · obtain ⟨c,hc,hl,hf,ep⟩ := rest _ xb
      refine ⟨([p.2,p.1],L p) :: c,narrow_cons.mpr ⟨by simp,hc⟩,by simp [hl],?_,?_⟩
      · rw [decode_cons,hn]; exact prepend _ _ _ _ _ _ ay hp.symm hf
      · rw [decode_cons,eq]
        exact ((reverse_pair _ _ _).append ep).trans (pair_perm p _ _)

variable [DecidableEq α]

theorem freq (x a b : α) (w : List α) (h : Fresh a w b) :
    2 * w.count x + (if a = x then 1 else 0) + (if b = x then 1 else 0) ≤ w.length + 1 := by
  induction w generalizing a with
  | nil =>
    change a ≠ b at h
    simp only [List.count_nil,List.length_nil]
    split_ifs <;> first | omega | exact (h (by grind)).elim
  | cons y s ih =>
    rw [Fresh] at h
    specialize ih y h.2
    rw [List.length_cons]
    by_cases eq : y = x
    · subst y; simp [h.1] at ih ⊢; omega
    · rw [List.count_cons_of_ne eq]
      have cap : (if a = x then 1 else 0) ≤ 1 := by split <;> omega
      omega

theorem gap (a : α) (ps : List (α × α)) (few : (letters ps).count a < ps.length) :
    ∃ p ∈ ps, a ≠ p.1 ∧ a ≠ p.2 := by
  by_contra fail
  suffices ps.length ≤ (letters ps).count a by omega
  clear few
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have sub := ih fun ⟨q,hq,h⟩ => fail ⟨q,by simp [hq],h⟩
    rw [(letters_cons _ _).count_eq, List.length_cons]
    by_cases eq : a = p.1
    · rw [← eq,List.count_cons_self]
      have := List.count_le_count_cons (a := a) (b := p.2) (l := letters ps)
      omega
    · have e : a = p.2 := by_contra fun h => fail ⟨p,by simp,eq,h⟩
      rw [List.count_cons_of_ne (Ne.symm eq),← e,List.count_cons_self]
      omega

theorem reassemble (a b : α) (w : List α) (n : Nat) (len : w.length = 2*n)
    (h : Fresh a w b) :
    ∃ c : Code α, Narrow 2 c ∧ c.length ≤ 2*w.dedup.length ∧
      Fresh a (decode c) b ∧ (decode c).Perm w := by
  obtain ⟨ps,e,ne,sz⟩ := pair_up w n len (fun x => by have := freq x a b w h; omega)
  have first : ∃ t, t.Perm ps.dedup ∧
      (a ≠ b ∨ ∃ p u, t = p :: u ∧ a ≠ p.1 ∧ a ≠ p.2) := by
    by_cases ab : a = b
    · subst b
      have bound := freq a a a w h
      simp only [ite_true] at bound
      have pl := e.length_eq
      rw [letters_length] at pl
      obtain ⟨p,hp,px,py⟩ := gap a ps (by rw [e.count_eq]; omega)
      exact ⟨_, (List.perm_cons_erase (List.mem_dedup.mpr hp)).symm,
        .inr ⟨p,_,rfl,px,py⟩⟩
    exact ⟨_,.rfl,.inl ab⟩
  obtain ⟨t,et,ok⟩ := first
  let L := fun p => ps.count p
  have mem (p) : p ∈ t ↔ p ∈ ps := et.mem_iff.trans List.mem_dedup
  have same : (inflate L t).Perm ps := by
    apply List.perm_iff_count.mpr
    intro p
    rw [inflate_count]
    by_cases hp : p ∈ t
    · rw [(et.nodup_iff.mpr (List.nodup_dedup _)).count_of_mem hp, Nat.one_mul]
    · simp [List.count_eq_zero_of_not_mem hp, List.count_eq_zero_of_not_mem (mt (mem p).mpr hp)]
  obtain ⟨c,hc,lc,hf,ee⟩ := emit L t a b ok (fun p hp => ne p ((mem p).mp hp))
    (fun p hp => List.count_pos_iff.mpr ((mem p).mp hp))
  exact ⟨c,hc,by rw [lc,et.length_eq]; exact sz,hf,ee.trans ((letters_perm same).trans e)⟩

end Pairs
end CompressedJump
