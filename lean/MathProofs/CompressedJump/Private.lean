import MathProofs.CompressedJump.Solve

/-! # Comparing two labels by their greatest private successors -/
namespace CompressedJump.Scheduler
open Priority

variable {α : Type*}

def best (le : α → α → Bool) : List α → Option α
  | [] => none
  | x :: xs =>
    match best le xs with
    | none => some x
    | some y => if le x y then some y else some x

def Winner (r : α → Nat) (P : α → Prop) : Option α → Prop
  | none => ∀ z, ¬ P z
  | some y => P y ∧ ∀ z, P z → r z ≤ r y

theorem best_spec {r : α → Nat} {le : α → α → Bool} {xs : List α}
    (ok : ∀ a ∈ xs, ∀ b ∈ xs, le a b = true ↔ r a ≤ r b) :
    Winner r (· ∈ xs) (best le xs) := by
  induction xs with
  | nil => simp [best,Winner]
  | cons a s ih =>
    specialize ih (fun x hx y hy => ok x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    rw [best]
    cases e : best le s with
    | none =>
      rw [e,Winner] at ih
      exact ⟨by simp,fun x hx => ((List.mem_cons.mp hx).resolve_right (ih x)) ▸ le_rfl⟩
    | some y =>
      rw [e,Winner] at ih
      have cmp := ok a (by simp) y (List.mem_cons_of_mem _ ih.1)
      dsimp only
      split
      · next h =>
        refine ⟨List.mem_cons_of_mem _ ih.1,fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact cmp.mp h
        · exact ih.2 _ hx
      · next h =>
        refine ⟨by simp,fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact le_rfl
        · exact (ih.2 _ hx).trans (le_of_not_ge (mt cmp.mpr h))

def duel (le : α → α → Bool) (fallback : Bool) : Option α → Option α → Bool
  | none, none => fallback
  | none, some _ => true
  | some _, none => false
  | some a, some b => le a b

variable [PartialOrder α] {r : α → Nat} {w : List α} {sig : α → List Nat}
    {x y : α}

def Exclusive (w : List α) (x y z : α) := z ∈ w ∧ x < z ∧ ¬ y < z

theorem gain (s : Sequential r w sig) (hx : x ∈ w) (hy : y ∈ w)
    (rank : r x ≤ r y) {z : α} (hz : Exclusive w x y z) :
    ∃ v, Exclusive w y x v ∧ r z < r v := by
  have yx : ¬ y ≤ x := fun le => hz.2.2 (le.trans_lt hz.2.1)
  have xy : ¬ x ≤ y := fun le =>
    (s.reverse _ hx _ hy (lt_of_le_of_ne le (fun e => yx e.ge))).not_ge rank
  have yz : ¬ y ≤ z := fun le =>
    hz.2.2 (lt_of_le_of_ne le (fun e => xy (hz.2.1.le.trans e.ge)))
  obtain ⟨v,hv,yv,xv,le⟩ := s.ranking.exchange _ hy _ hx _ hz.1 yx xy rank hz.2.1 yz
  exact ⟨v,⟨hv,yv,fun lt => xv lt.le⟩,lt_of_le_of_ne le (fun e =>
    hz.2.2 ((s.inj _ hz.1 _ hv e).symm ▸ yv))⟩

theorem duel_spec {a b : Option α} {le : α → α → Bool} {fallback : Bool}
    (s : Sequential r w sig) (hx : x ∈ w) (hy : y ∈ w)
    (wa : Winner r (Exclusive w x y) a) (wb : Winner r (Exclusive w y x) b)
    (fb : (∀ z ∈ w, x < z ↔ y < z) → (r x ≤ r y ↔ fallback = true))
    (cmp : ∀ u v, Exclusive w x y u → Exclusive w y x v → (le u v = true ↔ r u ≤ r v)) :
    duel le fallback a b = true ↔ r x ≤ r y := by
  cases a <;> cases b <;> simp only [Winner] at wa wb
  · exact (fb (fun z hz => ⟨fun xz => Classical.byContradiction fun yz => wa z ⟨hz,xz,yz⟩,
      fun yz => Classical.byContradiction fun xz => wb z ⟨hz,yz,xz⟩⟩)).symm
  · refine iff_of_true rfl (le_of_not_gt fun lt => ?_)
    obtain ⟨v,hv,_⟩ := gain s hy hx lt.le wb.1
    exact wa v hv
  · refine iff_of_false (by simp [duel]) (fun h => ?_)
    obtain ⟨v,hv,_⟩ := gain s hx hy h wa.1
    exact wb v hv
  · rw [duel,cmp _ _ wa.1 wb.1]
    constructor
    · intro h
      by_contra! lt
      obtain ⟨v,hv,gt⟩ := gain s hy hx lt.le wb.1
      exact gt.not_ge ((wa.2 _ hv).trans h)
    · intro h
      obtain ⟨v,hv,gt⟩ := gain s hx hy h wa.1
      exact gt.le.trans (wb.2 _ hv)

end CompressedJump.Scheduler
