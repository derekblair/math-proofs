import MathProofs.CompressedJump.PowerMove

/-! # Amortizing tied moves by the number of missing types -/
namespace CompressedJump.Scheduler.Fast
open Batch Bulk
variable {α : Type*} [DecidableEq α] {s : Data α} {A B T U u v : List α}
    {x y z d : α} {f r : α → Int} {mode : Mode} {H : Int} {k n : Nat}

theorem Live.tied_last (l : Live s A r x u z) (t : Top A (value s r) H T)
    (many : 2 ≤ T.length) (run : mode ≠ .tail) (one : ∃ a ∈ T, r a = 1) :
    Done s A r x mode u z A.length := by
  have len := t.nd.length_le_of_subset t.sub
  have short := tied_short l.path t many l.left one
  have zero : rounds s.N A r (value s r) H = 0 := by
    by_contra nz
    obtain ⟨a,m,e⟩ := one
    have := ((rounds_iff t l.pos).mp (Nat.one_le_iff_ne_zero.mpr nz)).2.1 _ m
    omega
  cases u with
  | nil => exact (l.empty _).mono (by omega)
  | cons a u =>
    simp only [List.length_cons] at short
    exact (l.literal (by rw [l.tied_step t many run,zero];rfl) l.tail.slowTail).mono (by omega)

/-- On a fixed top set only the first round may fail to repeat.
Growing the set replenishes that one unit of credit. -/
theorem Live.tied (l : Live s A r x u z) (t : Top A (value s r) H T)
    (many : 2 ≤ T.length) (run : mode ≠ .tail) {e : Nat}
    (ready : e = 0 → Ready s.key.tie true T (some x))
    (credit : 2*(A.length-T.length) + e ≤ n) :
    Done s A r x mode u z (A.length + n + 1) := by
  induction n using Nat.strong_induction_on generalizing T H x u mode r e with
  | h n ih =>
    let G := group s A r H
    let b := arrange (some x) G
    let v := arrange (stop true b) G
    have gt : Top A (value s r) H G := group_top l.pos l.nd t
    have perm : b.Perm T := (arrange_perm ..).trans (same_group gt t)
    have lb := perm.length_eq
    have len : 2 ≤ G.length := (same_group t gt).length_eq ▸ many
    have ord : G.Pairwise (fun a b => s.key.tie b a) := sorted_group l.ok l.cap
    have first : Block s.key.tie (some x) b := arranged _ gt.nd len ord
    have second : Block s.key.tie (stop true b) v := arranged _ gt.nd len ord
    have tb := top_perm t perm
    let k := rounds s.N A r (value s r) H
    have finish := tied_end tb (by omega) l.pos l.bound (show k = _ from rfl)
    by_cases zero : k = 0
    · rw [zero] at finish
      rcases finish with one | ⟨a,m,out,eq⟩
      · exact (l.tied_last tb (by omega) run (by simpa using one)).mono (by omega)
      · exact (out ((tb.mem _).mpr ⟨m,by simpa using eq⟩)).elim
    let j := if v = b then k else 1
    have pj : 0 < j := by unfold j;split <;> omega
    have le : j ≤ k := by unfold j;split <;> omega
    have low := ((rounds_iff tb l.pos).mp le).2.2
    have self : ∀ a ∈ b, s.key.tie a a :=
      fun _ m => self_tie l.ok l.cap (l.pos _ (tb.sub m))
    have path : Walk s.key.tie true A (some x) (value s r) (copies b j) := by
      by_cases same : v = b
      · exact repeat_round tb (List.ne_nil_of_length_pos (by omega)) first
          (same ▸ second) self low
      · rw [show j = 1 by simp [j,same]]
        simpa [copies] using (Bulk.one (ban := true) tb first self)
    obtain ⟨w,y,endB,l',ret⟩ := l.fire (by omega) pj path (leaves_top tb l.pos le)
      (mode := mode) (fun a => by rw [l.tied_step t many run];rw [tieMove,ite_eq_right zero])
    have adv := advance tb l.nd low
    rw [← value_shift] at adv
    rcases adv with ⟨U,tu,grow⟩ | ⟨same,no⟩
    · have := tu.nd.length_le_of_subset tu.sub
      have later := ih (2*(A.length-U.length)+1) (by omega) l' tu (by omega)
        (by decide : Mode.fast ≠ .tail) (e := 1) (by simp) le_rfl
      exact (ret _ later).mono (by omega)
    · by_cases rep : v = b
      · have eq : j = k := ite_eq_left rep
        rw [eq] at no
        obtain ⟨a,ma,h⟩ := finish.resolve_right no
        have one : shift r b j a = 1 := by simp [shift,tb.nd.count_of_mem ma,eq,h]
        exact (ret _ (l'.tied_last same (by omega) (by decide) ⟨a,ma,one⟩)).mono (by omega)
      · have extra : e ≠ 0 := by
          intro he
          obtain ⟨w,p,pr,bl,h⟩ := ready he
          have wperm := pr.trans perm.symm
          have bv : b.Perm v := (arrange_perm (some x) G).trans (arrange_perm _ _).symm
          exact rep (stable l.ok.sep (wperm.nodup_iff.mpr tb.nd) wperm bv bl
            (by rw [h];exact first) second).symm
        have nextReady : Ready s.key.tie true b (some y) := by
          refine ⟨b,some x,.rfl,first,?_⟩
          have ne : b ≠ [] := List.ne_nil_of_length_pos (by omega)
          cases h : b with
          | nil => exact (ne h).elim
          | cons a w => rw [h] at endB;exact endB
        have later := ih (2*(A.length-b.length)+0) (by omega) l' same (by omega)
          (by decide : Mode.fast ≠ .tail) (e := 0) (fun _ => nextReady) le_rfl
        exact (ret _ later).mono (by omega)

theorem Live.from_tie (l : Live s A r x u z) (t : Top A (value s r) H T)
    (many : 2 ≤ T.length) (run : mode ≠ .tail) : Done s A r x mode u z (3*A.length+2) :=
  (l.tied t many run (e := 1) (n := 2*A.length+1) (by simp) (by omega)).mono (by omega)

end CompressedJump.Scheduler.Fast
