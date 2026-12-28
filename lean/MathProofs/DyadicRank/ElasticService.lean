import MathProofs.DyadicRank.ElasticMixed
import MathProofs.DyadicRank.ElasticOutput

/-! A signed call between two arbitrary mixed traces. The input
directory can itself be the result of starting from no storage. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Route (Input)
open Sieve Sieve.Pinned
open Sieve.Pinned.Discovery.Bitmap
open Sieve.Pinned.Discovery.Bitmap.Elastic (Directory Event lookup mixed)
variable {n p : ℕ}

def mixedCall (d : Directory) (xs : List Event) (σ : PrimeTable.Screening)
    (N : Input n) (M : ℕ) (w : Rows n p) :=
  let q := Elastic.claim (lookup n d) N p
  match q.1 with
  | some (i,c,f) =>
    let b := mixed (Elastic.save d n q.2) xs
    let y := sendElastic (lookup n b) i σ M w c f
    (y.1,Elastic.save b n y.2)
  | none => (none,d)

theorem mixedCall_spec (prior xs : List Event) (σ : PrimeTable.Screening)
    (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hi : (⟨n,.drop (lookup n (mixed [] prior)).next⟩ : Event) ∉ xs) :
    let d := mixed [] prior
    let s := lookup n d
    let b := mixed (Elastic.save d n (Elastic.claim s N p).2) xs
    ∃ z u, mixedCall d xs σ N M w = (some z,u) ∧
      readInts (Role p) (Fin n) z.1 = Matrix.of (Pinned.entry N w) ∧ z.1.size = (2+p)*n ∧
      z.2 + reservationSaving N p ≤ reservationLimit σ N M p + pageFee N p +
        (setupFee n (universal n)+s.insertCost+(1+pageWidth n)+2) +
        sendFee (outputBits n M p+1) ((2+p)*n) ∧
      (lookup n u).Fits ∧ (lookup n u).live = (lookup n b).live.erase s.next ∧
      (∀ j, j ≠ s.next → (lookup n u).read j = (lookup n b).read j) ∧
      ∀ m, n ≠ m → lookup m u = lookup m (mixed d xs) := by
  let d := mixed [] prior
  let s := lookup n d
  let b := mixed (Elastic.save d n (Elastic.claim s N p).2) xs
  have hb : lookup n b = Elastic.run (Elastic.claim s N p).2 (Elastic.project n xs) := by
    unfold b
    rw [Elastic.mixed_eq,Elastic.lookup_save]
  have hf : s.Fits := (Elastic.mixed_size prior n).1
  obtain ⟨hq,z,t,hy,hv,hs,hc,ht,hl,ha⟩ := sendElastic_spec hf σ o N hn M w hm hw
    (Elastic.project n xs) (Elastic.project_protect n s.next xs hi)
  rw [← hb] at hy hl ha
  refine ⟨z,Elastic.save b n t,?_,hv,hs,hc,?_,?_,?_,?_⟩
  · change mixedCall d xs σ N M w = _
    dsimp only [b,s] at hq hy ⊢
    simp only [mixedCall,hq,hy]
  · rw [Elastic.lookup_save]; exact ht
  · rw [Elastic.lookup_save]; exact hl
  · rw [Elastic.lookup_save]; exact ha
  · intro m h
    change lookup m (Elastic.save b n t) = lookup m (mixed d xs)
    rw [Elastic.lookup_other b h]
    unfold b
    rw [Elastic.mixed_eq,Elastic.mixed_eq,Elastic.lookup_other d h]

end DyadicRank.Cache.Slots.Deferred.Direct
