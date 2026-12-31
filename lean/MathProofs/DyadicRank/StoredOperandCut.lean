import MathProofs.DyadicRank.StoredOperandProject

/-! Scatter both sides of the actual selected strip. Two dirty
banks are supplied per live coordinate. No zeroing is required. -/
noncomputable section
namespace DyadicRank.StoredOperand
open Hier (Strip)
open StoredPath (Heap PanelAt)
open StoredDispatch (Source Work Ready Covers pullRate Kept)
open Route (Input panel)
open StoredStream (clean)
open StoredPivot (strip cutFee)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n b q r A u U : ℕ} {s : Heap} {N : Input n} {f : Source n}
variable {w : Work} {xs ys : List (Fin n)}

abbrev Pair := Bank × Bank

def Holds (b : ℕ) (xs ys : List (Fin n)) (a : StoredRelay.Term n q) (d : Pair) :=
  Image b xs a.1 d.1 ∧ Image b ys a.2 d.2

def fill (b : ℕ) (xs ys : List (Fin n)) :
    Strip (Fin n) (ZMod q) → List Pair → List Pair × ℕ
  | a::as, d::ds =>
    let i := scatter b a.1 xs d.1
    let j := scatter b a.2 ys d.2
    let z := fill b xs ys as ds
    ((i.1,j.1)::z.1,i.2+j.2+z.2)
  | _, _ => ([],0)

def Room (n b : ℕ) (ds : List Pair) :=
  ∀ d ∈ ds, n*b ≤ d.1.size ∧ n*b ≤ d.2.size

theorem fill_spec [NeZero q] (hq : q ≤ 2^b) (xs ys : List (Fin n))
    (a : Strip (Fin n) (ZMod q)) (ds : List Pair) (hd : Room n b ds)
    (hl : a.length ≤ ds.length) :
    let z := fill b xs ys a ds
    List.Forall₂ (Holds (q := q) b xs ys) a z.1 ∧
      z.2 = (xs.length+ys.length)*a.length*cell n b := by
  induction a generalizing ds with
  | nil =>
    cases ds <;> refine ⟨.nil,?_⟩ <;> simp [fill]
  | cons a as ih =>
    cases ds with
    | nil => simp at hl
    | cons d ds =>
      obtain ⟨hm,ht⟩ := hd d List.mem_cons_self
      obtain ⟨_,hi,hc⟩ := scatter_spec hq a.1 xs hm
      obtain ⟨_,hj,hp⟩ := scatter_spec hq a.2 ys ht
      obtain ⟨hv,hz⟩ := ih ds (fun i h => hd i (List.mem_cons_of_mem _ h))
        (Nat.le_of_succ_le_succ hl)
      simp only [fill,hc,hp,hz,List.length_cons]
      exact ⟨.cons ⟨hi,hj⟩ hv,by ring⟩

def supply (A u b q r : ℕ) (f : Source n) (d : Bank) (xs ys : List (Fin n))
    (w : Work) (ds : List Pair) :=
  let z := StoredPorts.pull b q r f (StoredPath.view n A d u) xs.toFinset ys.toFinset.card w
  let y := fill b xs ys z.1 ds
  (y.1,z.2.1,z.2.2+y.2)

set_option maxHeartbeats 1800000 in
theorem supply_spec [Fact q.Prime] (hq : q ≤ 2^b) (hf : Covers N q U f)
    (hp : PanelAt A s (panel (clean N) xs ys).1 u) (hr : 1 ≤ r)
    (hx : xs.Nodup) (hy : ys.Nodup) (hk : StoredCut.rank N xs.toFinset ys.toFinset ≤ r)
    (hw : Ready n b r w) (ds : List Pair) (hd : Room n b ds) (hl : r ≤ ds.length) :
    let z := supply A u b q r f s.mem xs ys w ds
    List.Forall₂ (Holds b xs ys) (strip (ZMod q) N xs.toFinset ys.toFinset) z.1 ∧
      Kept n b r w z.2.1 ∧ z.2.2 ≤ cutFee q N xs.toFinset ys.toFinset *
        (pullRate n b r U + cell n b) := by
  let a := strip (ZMod q) N xs.toFinset ys.toFinset
  have ha : a.length ≤ ds.length :=
    (StoredPivot.strip_spec (q := q) N _ _).1.trans (hk.trans hl)
  obtain ⟨hi,hc⟩ := fill_spec hq xs ys a ds hd ha
  obtain ⟨he,hv,ht⟩ := StoredDispatch.pull_spec hq hf hr xs ys hk hw
  dsimp only [supply]
  rw [StoredPath.view_eq hp]
  have hz : StoredPorts.pull b q r f (StoredPorts.view (panel (clean N) xs ys).1)
      xs.toFinset ys.toFinset.card w =
      StoredDispatch.pull b q r f (panel (clean N) xs ys).1 xs.toFinset ys.toFinset.card w := rfl
  rw [hz,he,Nat.mul_add]
  refine ⟨hi,hv,Nat.add_le_add ht (hc.trans_le (Nat.mul_le_mul_right _ ?_))⟩
  rw [← List.toFinset_card_of_nodup hx,← List.toFinset_card_of_nodup hy]
  exact Nat.le_add_left _ _

end DyadicRank.StoredOperand
