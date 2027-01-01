import MathProofs.HasseJump.BagGuideBuild

/-! # Search work of the executable guide

On every nonterminal call count ternary assignments, generated unit arcs,
residual probes and unwinds, and deletion-tree visits. Charge the whole
second forest even on first-test success, and all siblings even after a
failed child. This bounds the indicated operations also on failure. It
leaves the costs of manipulating sets and growing components separate.
-/

namespace HasseJump.Frontier.Detour.Guide
open Finset Detour

variable {n t p : ℕ} {G : Fin n → Fin n → Bool} {U B W S : Area n}

def materials (G : Fin n → Fin n → Bool) (U W : Area n) (t : ℕ) :=
  ∑ c ∈ queries W t, (network G U W t c.1 c.2).length

def splitCharge (G : Fin n → Fin n → Bool) (U W : Area n) (t p : ℕ) :=
  (colours W).card + materials G U W t + arcWork G U W t + growVisits (induced G U) W t p

def splitLimit (n t p : ℕ) :=
  3^(4*t+1) + 3^(4*t+1)*((3*n+n*n)*(t+1)+n) +
    3^(4*t+1)*(t+1)*scanBound n t + 2^(4*t+1)*((t+1)*(p+1)^t)

theorem splitCharge_le (sym : ∀ u v, G u v = G v u) (pos : 0 < p)
    (marks : W.card = 4*t+1) : splitCharge G U W t p ≤ splitLimit n t p := by
  have mat : materials G U W t ≤ 3 ^ W.card * ((3*n+n*n)*(t+1)+n) := by
    calc
      _ ≤ ∑ _c ∈ queries W t, ((3*n+n*n)*(t+1)+n) :=
        sum_le_sum fun c _ => network_length G U W t c.1 c.2
      _ = (queries W t).card * ((3*n+n*n)*(t+1)+n) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (queries_le W t)
  have flow := (arcWork_le G U W t).trans (Nat.mul_le_mul_right _ (trials_le W t))
  have trees := growVisits_le (G := induced G U) (W := W) (t := t) (induced_sym sym) pos
  have bound := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (card_colours W).le mat) flow) trees
  rw [marks] at bound
  exact bound

def charge (G : Fin n → Fin n → Bool) (t p : ℕ) : ℕ → Area n → Area n → ℕ
  | 0, _, _ => 0
  | k+1, U, B =>
    if U.card ≤ 4*t+1 then 0
    else
      let W := padMarks U B t
      splitCharge G U W t p +
        match chooseSplit G U W t p with
        | none => 0
        | some (S,Y) =>
          ∑ D ∈ (parts (induced G U) U S).toFinset,
            if D ∩ Y = ∅ then charge G t p k (D ∪ S) ((D ∩ W) ∪ S) else 0

theorem interiors_le (sym : ∀ u v, G u v = G v u) (inside : W ⊆ U) (S : Area n) :
    (∑ D ∈ residual (induced G U) U S, (D \ W).card) ≤ U.card - W.card := by
  rw [← card_sdiff_of_subset inside, sum_card_biUnion (fun D => D \ W)]
  · apply card_le_card
    intro x hx
    obtain ⟨D,hD,m⟩ := mem_biUnion.mp hx
    obtain ⟨v,hv,rfl⟩ := residual_mem hD
    exact sdiff_subset_sdiff (sideOf_induced_subset (mem_sdiff.mp hv).1) (subset_refl _) m
  intro D hD E hE ne
  obtain ⟨v,hv,rfl⟩ := residual_comp hD
  obtain ⟨w,hw,rfl⟩ := residual_comp hE
  exact ((sideOf_apart (induced_sym sym) hv hw).resolve_left ne).mono sdiff_subset sdiff_subset

theorem charge_le (sym : ∀ u v, G u v = G v u) (pos : 0 < p) (k : ℕ)
    (sub : B ⊆ U) (size : B.card ≤ 4*t) :
    charge G t p k U B ≤ (U \ B).card * splitLimit n t p := by
  induction k generalizing U B with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [charge]
    split
    · exact Nat.zero_le _
    next big =>
      let W := padMarks U B t
      obtain ⟨_,inside,marks⟩ := padMarks_spec sub size (Nat.le_of_not_ge big)
      have bound := splitCharge_le (U := U) sym pos marks
      have room : 1+(U.card-W.card) ≤ (U \ B).card := by
        rw [card_sdiff_of_subset sub]
        change 1+(U.card-(padMarks U B t).card) ≤ _
        omega
      apply le_trans _ (Nat.mul_le_mul_right (splitLimit n t p) room)
      rw [add_mul, one_mul]
      apply Nat.add_le_add bound
      cases e : chooseSplit G U (padMarks U B t) t p with
      | none => exact Nat.zero_le _
      | some q =>
        rcases q with ⟨S,Y⟩
        have ok := chooseSplit_ok sym pos inside marks e
        apply le_trans _ (Nat.mul_le_mul_right _ (interiors_le sym inside S))
        dsimp only
        rw [parts_eq, sum_mul]
        apply sum_le_sum
        intro D hD
        split
        · next miss =>
            obtain ⟨v,hv,rfl⟩ := residual_mem hD
            have subD := sideOf_induced_subset (G := G) (S := S) (mem_sdiff.mp hv).1
            obtain ⟨_,_,b,fit⟩ := ok.child inside marks subD hD miss
            have off : Disjoint (sideOf (induced G U) univ S v) S :=
              disjoint_left.mpr fun _ m => (mem_sdiff.mp (Detour.mem_sideOf.mp m).1).2
            have low := ih b fit
            rwa [child_interior off] at low
        exact Nat.zero_le _

theorem charge_root (sym : ∀ u v, G u v = G v u) (pos : 0 < p) (t : ℕ) :
    charge G t p (n+1) univ ∅ ≤ n * splitLimit n t p := by
  simpa using charge_le (t := t) (U := univ) sym pos (n+1) (empty_subset _) (by simp)

end HasseJump.Frontier.Detour.Guide
