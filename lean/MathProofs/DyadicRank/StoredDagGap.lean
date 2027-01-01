import MathProofs.DyadicRank.StoredDagBipartite
import MathProofs.DyadicRank.StoredDagLocal

/-! An obstruction for this particular compiler. Even the actual
instruction count can exceed any fixed multiple of the rank quota.
The argument makes no assertion about other algorithms. -/
noncomputable section
namespace DyadicRank.StoredDag
open Finset
open Sieve.Pinned (allowed mem_allowed eligible circuit)
open MomentGrid (rankScale)
open MomentLocal (quota)
variable {n p : ℕ} {S : Finset (Fin n)}

theorem eligible_outer (hp : S.card = p) :
    Sᶜ.offDiag ⊆ eligible (across S) p := by
  intro t ht
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp ht
  have hl := mem_compl.mp hx
  have hr := mem_compl.mp hy
  have hs : S ⊆ allowed (across S) t.1 t.2 := by
    intro a ha
    rw [mem_allowed]
    refine ⟨fun e => hl (e ▸ ha),fun e => hr (e ▸ ha),?_,?_⟩
    · simp [across,hl,ha]
    · simp [across,ha,hr]
  exact mem_filter.mpr ⟨mem_univ _,hne,hp.symm.trans_le (card_le_card hs)⟩

theorem quadratic (hp : S.card = p) :
    Sᶜ.card*(Sᶜ.card-1) ≤ (program (circuit (across S) p)).code.length := by
  have h := (card_le_card (eligible_outer hp)).trans (pair_floor _ _)
  rw [offDiag_card] at h
  rw [Nat.mul_sub_one]
  exact h

theorem gap (hp : S.card = p) (hm : p+1 ≤ Sᶜ.card) (c : ℕ)
    (hc : c*(4*p+2*rankScale 2 p) < Sᶜ.card-1) :
    c*quota n (Arena.entries (across S)) 2 p < (program (circuit (across S) p)).code.length := by
  have hn : n+1 ≤ 2*Sᶜ.card := by
    rw [card_compl,Fintype.card_fin,hp] at hm ⊢
    omega
  have hu : 0 < Sᶜ.card := by omega
  calc
    _ ≤ c*(2*p*Sᶜ.card*2+2*Sᶜ.card*rankScale 2 p) := by
      rw [quota,entries,hp]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _)
    _ = Sᶜ.card*(c*(4*p+2*rankScale 2 p)) := by ring
    _ < Sᶜ.card*(Sᶜ.card-1) := Nat.mul_lt_mul_of_pos_left hc hu
    _ ≤ _ := quadratic hp

end DyadicRank.StoredDag
