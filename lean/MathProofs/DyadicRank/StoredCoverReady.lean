import MathProofs.DyadicRank.StoredCoverSelect
import MathProofs.DyadicRank.StoredQuotGap

/-! Return one source independent of the prime. Loop completion
recovers every instance of the preceding complete-graph obstruction. -/
namespace DyadicRank.StoredCover
open Route (Input)
open MomentLocal (quota)
open StoredJet (Program)
open StoredQuot (labels count)
open MomentTail (complete)
variable {n p r U : ℕ} {N : Input n}

theorem ready (hn : ∀ x, x ∉ N x) (hp : 0 < p) (hu : capacity N ≤ U) :
    ∃ P, select N p U = some P ∧ (∀ q, StoredFast.Literal q N P) ∧
      Tape.Ram.SimpleCode P.code ∧ P.code.length ≤ U*rate p ∧ P.k+1 ≤ U*rate p := by
  obtain ⟨hb,ht⟩ := max_le_iff.mp hu
  rw [select_eq]
  by_cases h : count N (labels N) ≤ U
  · have hm := Nat.mul_le_mul_left U (le_max_left (StoredQuot.rate p) (8+2*factor p))
    obtain ⟨hs,hk,hl⟩ := StoredQuot.generate_spec N p
    have he := hl.trans (StoredQuot.fit p (max_le_iff.mp hb).1 (max_le_iff.mp hb).2 h)
    rw [ite_eq_left h]
    exact ⟨_,rfl,fun _ v => StoredQuot.generate_eq hn hp v,hs,he.trans hm,hk.trans (he.trans hm)⟩
  · have hv := (min_le_iff.mp ht).resolve_left h
    obtain ⟨hs,hk,_⟩ := generate_spec N p
    have he := fits N p (max_le_iff.mp hb).1 hv
    rw [ite_eq_right h,ite_eq_left hv]
    exact ⟨_,rfl,fun _ v => generate_eq N hp v,hs,he,hk.trans he⟩

theorem within (hr : 1 ≤ r) (hp : 3 ≤ p) :
    capacity N ≤ quota n (Arena.entries N) r p ↔
      load N ≤ quota n (Arena.entries N) r p := by
  obtain ⟨hn,he⟩ := MomentLocal.quota_base n (Arena.entries N) hr hp
  rw [capacity,max_le_iff,and_iff_right (max_le hn he)]

theorem complete_le (n : ℕ) : visits (complete n) ≤ n := by
  have hm (x y : Fin n) : y ∈ loops (complete n) x := by
    by_cases h : y = x <;> simp [loops,complete,h]
  refine StoredQuot.disjoint_bound (fun x y => iff_of_true (hm x y) (hm y x)) ?_
  intro a x y _ _
  ext z
  simp only [List.mem_toFinset,hm]

theorem rescue (hp : 3 ≤ p) (hn : 5 ≤ n) :
    select (complete n) p (quota n (Arena.entries (complete n)) 1 p) =
      some (generate (complete n) p) := by
  have h := StoredQuot.gap (n := n) 1 p (by omega)
  rw [Nat.one_mul] at h
  have hv := (complete_le n).trans ((Nat.le_succ n).trans
    (MomentLocal.quota_base n (Arena.entries (complete n)) (le_refl 1) hp).1)
  rw [select_eq,ite_eq_right (not_le.mpr h),ite_eq_left hv]

end DyadicRank.StoredCover
