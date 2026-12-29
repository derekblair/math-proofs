import MathProofs.DyadicRank.MomentEmitTight
import MathProofs.DyadicRank.MomentKeyProgram

/-! A reorder can change which summand uses an offset first. Its
largest offset is invariant because the accumulator stays on the
left. In particular the tight result also holds for the ID lists. -/
noncomputable section
namespace DyadicRank.MomentEmit
open Finset MomentKey
open Tape.Formula (collect_peak_iff gather)
open MomentLevel (EqualOn halves_union)
open MomentShore (build need)
variable {I V W J : Type} {n : ℕ}

theorem loop_image {xs : List V} {s : Finset W} (idOf : V → W)
    (hm : ∀ a ∈ xs, idOf a ∈ s) (ho : ∀ b ∈ s, ∃ a ∈ xs, idOf a = b)
    (f : V → Ticket J) (g : W → Tape.Formula J)
    (h : ∀ a, (f a).expr.peak = (g (idOf a)).peak) :
    (loop xs f).expr.peak = (gather s g).peak := by
  have eq (d : ℕ) : (loop xs f).expr.peak ≤ d ↔ (gather s g).peak ≤ d := by
    simp only [loop,gather,collect_peak_iff,mem_toList]
    constructor
    · intro hh b hb
      obtain ⟨a,ha,rfl⟩ := ho b hb
      rw [← h]
      exact hh a ha
    · intro hh a ha
      rw [h]
      exact hh _ (hm a ha)
  exact Nat.le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

variable [DecidableEq I] [Fintype I]

set_option maxHeartbeats 1200000 in
theorem keyed_peak (N : Route.Input n) (E : I → I → Prop) (he : ∀ i, ¬E i i)
    (d : ℕ) (vs : List (Fin n)) (P : ℕ → Book n)
    (A : Finset I) (fs : List (Frame n I)) (M : I → Fin n → Prop)
    (h : Ready N P d vs) (hn : vs.Nodup) (hm : EqualOn vs.toFinset (test E fs) M) :
    (draw E (plan d vs P).1 A fs).expr.peak = (build N E d vs A M).peak := by
  induction d generalizing vs P A fs M with
  | zero =>
    exact congrArg Tape.Formula.peak (end_test (N := N) hm E he A)
  | succ d ih =>
    obtain ⟨hl,hr⟩ := h.split hn
    obtain ⟨hx,hy⟩ := h.children hn
    obtain ⟨nl,nr,_⟩ := shores hn
    have hu := (h 0 (Nat.succ_pos d)).1
    have h₁ : EqualOn (left vs).toFinset (test E fs) M := by
      intro i x hi
      exact hm i x (by rw [← halves_union vs]; exact mem_union_left _ hi)
    have h₂ : EqualOn (right vs).toFinset (test E fs) M := by
      intro i x hi
      exact hm i x (by rw [← halves_union vs]; exact mem_union_right _ hi)
    simp only [plan,draw,build]
    by_cases ha : A = ∅
    · simp only [ite_eq_left ha]
    rw [ite_eq_right ha,ite_eq_right ha]
    have hp := splits_perm A
    refine loop_image id (fun _ hB => mem_toList.mp (hp.mem_iff.mp hB))
      (fun B hB => ⟨B,hp.mem_iff.mpr (mem_toList.mpr hB),rfl⟩) _ _ fun B => ?_
    obtain ⟨hs,hv,hc⟩ := palette_spec hl hr (halves_union vs) B (A \ B)
    have ht := tuples_perm hs B (A \ B)
    refine loop_image (MomentKey.decode (B := B) (C := A \ B) (P 0))
      (fun a _ => decode_mem hc a) ?_ _ _ ?_
    · intro u hmem
      obtain ⟨a,heq⟩ := decode_onto hc u hmem
      exact ⟨a,ht.mem_iff.mpr (mem_toList.mpr (mem_univ a)),heq⟩
    · intro a
      have ha' := get_valid hs hv a
      exact congrArg₂ (max : ℕ → ℕ → ℕ)
        (ih _ _ _ _ _ hx nl (push h₁ hl hu (A \ B) (get a) ha'))
        (congrArg Nat.succ (ih _ _ _ _ _ hy nr (push h₂ hr hu B (get a) ha')))

theorem key_eq (o : Order (Fin n)) (N : Route.Input n) (p : ℕ) :
    (MomentKey.program o N p).expr.peak = (MomentShore.program o N p).peak := by
  rw [MomentKey.program,MomentShore.program]
  by_cases hn : n = 0
  · simp only [ite_eq_left hn]
  rw [ite_eq_right hn,ite_eq_right hn]
  exact keyed_peak N (need p) (no_loops p) (depth o) o.vertices (books o N) univ []
    (fun _ _ => True) (ready o N) o.nodup (fun _ _ _ => Iff.rfl)

end DyadicRank.MomentEmit
