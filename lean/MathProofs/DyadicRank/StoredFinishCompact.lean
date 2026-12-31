import MathProofs.DyadicRank.StoredFinishScan

/-! Retire the last wide field immediately after its read. A single
mask gives the shorter biased representation, even for a singleton
interval. The narrow block aliases the wide one at its base. -/
noncomputable section
namespace DyadicRank.StoredFinish
open Arena (Word)
open Batch (bits lt_two_pow)
open StoredReserve (Files Program localRun emptyFiles)
open StoredTranslate (Block chain chain_run Runs)
open MomentPacked (view)
open Radix.PrimeTape (Entry)
variable {ws : List ℕ} {s k b B A U C : ℕ} {qs : List ℕ}

def shrink (a : Block ws s k) (h : bits B+1 ≤ k) : Block ws s (bits B+1) :=
  ⟨a.slot,(Nat.add_le_add_left (Nat.mul_le_mul_left s h) 0).trans a.room⟩

def compact (a : Block ws s k) (h : bits B+1 ≤ k) : Program ws Unit :=
  let mask := (StoredBias.invert (bits B) B).1
  sweep a (shrink a h)
    (fun _ x => .done (StoredBias.encode (bits B) mask x.val).1) s

def Packed (a : Block ws s k) (B : ℕ) (z : Fin s → ℤ) (f : Files ws) :=
  ∀ i, view 0 s (bits B+1) (f a.slot) i = Cache.bias (bits B) (z i)

theorem compact_run (a : Block ws s k) (h : bits B+1 ≤ k) (A : ℕ) (z : Fin s → ℤ)
    (co : qs.Pairwise Nat.Coprime) (hp : ∀ q ∈ qs, Nat.Prime q)
    (hb : ∀ q ∈ qs, q ≤ 2^b) (hs : 2*B < qs.prod) (hk : qs.prod < 2^k)
    (hz : ∀ i, |z i| ≤ (B : ℤ)) {f : Files ws} (hf : Sized f) (hx : Holds a b B z qs f) :
    ∃ g, Packed a B z g ∧
      Runs A f (compact a h) () g (s*(a.rate A+(shrink a h).rate A)) := by
  let op := fun (_ : Fin s) (x : Word k) =>
    (Program.done (StoredBias.encode (bits B) (StoredBias.invert (bits B) B).1 x.val).1 :
      Program ws (Word (bits B+1)))
  have hop (g : Files ws) (_ : Apart a.slot f g) (i : Fin s) :
      localRun A (op i (word b k B (z i) qs)) g = (Cache.bias (bits B) (z i),g,0) := by
    simp only [op,localRun,final_eq (z i) co hp hb hs hk (hz i)]
  obtain ⟨g,hg,hr⟩ := map_run a (shrink a h) rfl h hf (fun i => word b k B (z i) qs)
    (fun i => Cache.bias (bits B) (z i)) hx op hop
  rw [Nat.add_zero] at hr
  exact ⟨g,hg,hr⟩

def finish (a : Block ws s k) (b : ℕ) (h : bits B+1 ≤ k) (y : Entry → Source ws s)
    (qs : List ℕ) (hp : ∀ q ∈ qs, Nat.Prime q) :=
  chain (scan a b B y qs hp) fun _ => compact a h

def cost (a : Block ws s k) (h : bits B+1 ≤ k) (A U C t : ℕ) :=
  t*rate a A U C+s*(a.rate A+(shrink a h).rate A)

theorem finish_run (a : Block ws s k) (h : bits B+1 ≤ k)
    (y : Entry → Source ws s) (z : Fin s → ℤ)
    (co : qs.Pairwise Nat.Coprime) (hp : ∀ q ∈ qs, Nat.Prime q)
    (hb : ∀ q ∈ qs, q ≤ 2^b) (hs : 2*B < qs.prod) (hk : qs.prod < 2^k)
    (hy : ∀ q ∈ qs, ∀ hq, Good a A U C q (y ⟨q,hq⟩) z)
    (hz : ∀ i, |z i| ≤ (B : ℤ)) :
    ∃ g, Packed a B z g ∧
      Runs A (emptyFiles ws) (finish a b h y qs hp) () g (cost a h A U C qs.length) := by
  obtain ⟨f,hf,hr⟩ := scan_run a y z co hp hb (by omega : B < 2^k) hk hy
  obtain ⟨g,hg,ht⟩ := compact_run a h A z co hp hb hs hk hz (sized (blank ws) hr) hf
  refine ⟨g,hg,?_⟩
  exact Runs.thenDo hr ht

def read (a : Block ws s k) (h : bits B+1 ≤ k) (i : Fin s) : Program ws ℤ :=
  chain ((shrink a h).get i) fun x => .done (Cache.readInt x)

theorem read_run (a : Block ws s k) (h : bits B+1 ≤ k) (A : ℕ) (z : Fin s → ℤ)
    (hz : ∀ i, |z i| ≤ (B : ℤ)) {f : Files ws} (hf : Packed a B z f) (i : Fin s) :
    localRun A (read a h i) f = (z i,f,(shrink a h).rate A) := by
  have he : view 0 s (bits B+1) (f (shrink a h).slot) i = Cache.bias (bits B) (z i) := hf i
  simp only [read,chain_run,Block.get_run,he,localRun,Nat.add_zero,
    Cache.bias_ok _ _ ((hz i).trans_lt (Int.ofNat_lt.mpr (lt_two_pow B)))]

end DyadicRank.StoredFinish
