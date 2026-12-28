import MathProofs.DyadicRank.ElasticService

/-! A completed call has a concrete command history. Consequently
the empty-start guarantee can be applied again to its output. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic
open Route (Input)
open Arena (Word)
variable {n : ℕ}

theorem claim_step (s : Store (pageWidth n)) (N : Input n) (p : ℕ) :
    ∃ x : Word (pageWidth n), (claim s N p).2 = s.insert x := by
  obtain ⟨a,he,ha,hv⟩ := provision_spec (universal_ports n)
  have hz := (page_empty ha).mpr (hv 0 (by change 0 < 1; decide))
  obtain ⟨b,_,hb,_⟩ := page_acquire ha hz N p
  exact ⟨encodePage b,by simp only [claim,he,hb,meterInsert_eq]⟩

theorem mixed_append (d : Directory) (xs ys : List Event) :
    mixed d (xs ++ ys) = mixed (mixed d xs) ys := by
  simp only [mixed,List.foldl_append]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic

namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route (Input)
open Sieve Sieve.Pinned
open Sieve.Pinned.Discovery.Bitmap
open Sieve.Pinned.Discovery.Bitmap.Elastic (Store Event lookup mixed)
variable {n p : ℕ}

theorem sendElastic_state (s : Store (pageWidth n)) (i : ℕ) (σ : PrimeTable.Screening)
    (M : ℕ) (w : Rows n p) (bill : ℕ × ℕ) (fee : ℕ) :
    (sendElastic s i σ M w bill fee).2 = (s.retire i).2 := by
  change (s.meterRetire i).1.2 = _
  rw [(Elastic.meters s i).2]

theorem mixedCall_history (prior xs : List Event) (σ : PrimeTable.Screening)
    (N : Input n) (M : ℕ) (w : Rows n p) :
    let d := mixed [] prior
    ∃ x : Arena.Word (pageWidth n), (mixedCall d xs σ N M w).2 =
      mixed [] (prior ++ (⟨n,.put x⟩ :: xs) ++ [⟨n,.drop (lookup n d).next⟩]) := by
  obtain ⟨x,hx⟩ := Elastic.claim_step (lookup n (mixed [] prior)) N p
  have hq := (Elastic.claim_spec (Elastic.mixed_size prior n).1 N p).1
  refine ⟨x,?_⟩
  rw [Elastic.mixed_append,Elastic.mixed_append]
  simp only [mixedCall,hq,sendElastic_state,hx]
  rfl

end DyadicRank.Cache.Slots.Deferred.Direct
