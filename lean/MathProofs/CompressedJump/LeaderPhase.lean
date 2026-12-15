import MathProofs.CompressedJump.LeaderMove

/-! # Linear fuel suffices for all moves through the exhausting letter -/
namespace CompressedJump.Scheduler.Fast
open Batch Bulk
variable {α : Type*} [DecidableEq α] {s : Data α} {A B T U u v : List α}
    {x y z d : α} {f r : α → Int} {mode : Mode} {H : Int} {k n : Nat}

theorem Live.leader (l : Live s A r x u z) (dom : Dominates A (value s r) d)
    (free : x ≠ d) (t : Top (A.erase d) (value s r) H T)
    (ne : 0 < T.length) (credit : A.length - T.length ≤ n) :
    Done s A r x .fast u z (5*A.length+3+n) := by
  induction n using Nat.strong_induction_on generalizing r H T x u with
  | h n ih =>
    let B := A.erase d
    let G := group s B r H
    let k := pairedRounds s.N B r (value s r) H d G.length
    obtain ⟨e,away,nd,_⟩ := erase_leader d dom.1 l.nd l.size
    have sub : B ⊆ A := fun _ m => List.mem_of_mem_erase m
    have pos : ∀ a ∈ B, 0 < r a := fun _ m => l.pos _ (sub m)
    have g : Top B (value s r) H G := group_top pos nd t
    have len := (same_group g t).length_eq
    have positive : 0 < G.length := by omega
    have self := self_tie l.ok l.cap (l.pos _ dom.1)
    have eq : k = pairedRounds s.N B r (value s r) H d G.length := rfl
    by_cases zero : k = 0
    · have finish := paired_end g positive pos (fun _ m => l.bound _ (sub m)) (l.pos _ dom.1) eq
      rw [zero] at finish
      apply Done.mono (l.near_start dom free g positive ?_) (by omega)
      rcases finish with (h | ⟨a,m,out,h⟩) | h | h
      · exact .inl (by simpa using h)
      · exact (out ((g.mem _).mpr ⟨m,by simpa using h⟩)).elim
      · exact .inr (.inl (by simpa using h))
      · exact .inr (.inr (by simpa using h))
    have block : Block s.key.tie none G := by
      have ord : G.Pairwise (fun a b => s.key.tie b a) := sorted_group l.ok l.cap
      cases h : G with
      | nil => trivial
      | cons a v =>
        rw [h] at ord
        exact ⟨by simp,fun b m _ => (List.pairwise_cons.mp ord).1 _ m,
          (List.pairwise_cons.mp ord).2⟩
    obtain ⟨le,_,gap⟩ := (paired_iff g positive pos (l.pos _ dom.1)).mp eq.le
    have low := ((rounds_iff g pos).mp le).2.2
    have path := dominant away self (p := some x) (by simp [free]) g positive block
      (fun _ m => self_tie l.ok l.cap (pos _ (g.sub m))) low gap
    have safe := leaves_paired away g positive pos (l.pos _ dom.1) eq.le
    have choose (a) : step s A r x a .fast = ⟨weave d G,k,.fast⟩ := by
      rw [l.lead_step dom (by decide),leadMove,ite_eq_right (by simp [free])]
      dsimp only
      rw [high_eq pos g positive]
      change (if k = 0 then _ else _) = _
      rw [ite_eq_right zero]
    obtain ⟨w,y,lastG,l',ret⟩ := l.fire (by rw [weave_length];omega) (by omega)
      (walk_perm _ path e.symm) (fun _ m => safe _ (e.subset m)) choose
    have free' : y ≠ d := by
      rintro rfl
      exact last_weave positive (fun m => away (g.sub m)) lastG
    have event := leader_event dom e away nd g positive l.pos l.bound eq (by omega)
    dsimp only at event
    rw [← value_shift] at event
    rcases event with ⟨dom',⟨U,tu,grow⟩ | ⟨tu,near⟩⟩
    · have := tu.nd.length_le_of_subset (show U ⊆ A from fun _ m => sub (tu.sub m))
      exact (ret _ (ih (A.length-U.length) (by omega) l' dom' free' tu (by omega)
        le_rfl)).mono (by omega)
    · exact (ret _ (l'.near_start dom' free' tu positive near)).mono (by omega)

theorem Live.free (l : Live s A r x u z) (dom : Dominates A (value s r) d)
    (free : x ≠ d) : Done s A r x .fast u z (6*A.length+3) := by
  obtain ⟨_,_,nd,ne⟩ := erase_leader d dom.1 l.nd l.size
  obtain ⟨_,_,t,m⟩ := peak nd (List.ne_nil_of_length_pos ne) (value s r)
  exact (l.leader dom free t m (n := A.length) (by omega)).mono (by omega)

theorem Live.complete (l : Live s A r x u z) {q : Nat} (small : A.length ≤ q) :
    decode (loop s A (ticks q) r x .fast) = u ++ [z] := by
  obtain ⟨d,dom⟩ | ⟨H,T,t,m⟩ := split_peak l.nd (by have := l.size;omega) (value s r)
  · by_cases free : x ≠ d
    · exact l.free dom free _ (by unfold ticks;omega)
    have e := not_ne_iff.mp free
    cases u with
    | nil => exact l.empty _ _ (by unfold ticks;omega)
    | cons a u =>
      have diff : a ≠ d := fun h => l.pick.2.1 (by rw [h,e])
      have stay : Dominates A (value s (spend r [a])) d := by
        rw [value_spend];exact dom.other diff
      exact l.literal (by rw [l.lead_step dom (by decide)];simp [leadMove,e])
        (l.tail.free stay diff) _ (by unfold ticks;omega)
  · exact l.from_tie t m (by decide) _ (by unfold ticks;omega)

end CompressedJump.Scheduler.Fast
