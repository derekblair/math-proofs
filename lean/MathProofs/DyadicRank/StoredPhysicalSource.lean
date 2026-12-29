import MathProofs.DyadicRank.StoredPhysicalBudget

/-! Number one source at the actual scratch size. The uniform payment
also works when there is no prime request and no replay. -/
noncomputable section
namespace DyadicRank.StoredPhysical
open StoredJet (Program Family Site)
open StoredNumber (prepare translated)
open StoredTraffic (Image)
open Radix
open Sieve.Pinned (Rows entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p b L M l : ℕ} {u : Bank} {N : Route.Input n}

def Valid (N : Route.Input n) (L q : ℕ) (P : Program n p) :=
  StoredFast.Literal q N P ∧ Tape.Ram.SimpleCode P.code ∧
    P.code.length ≤ L ∧ P.k+1 ≤ L

theorem prepare_spec (P : Program n p) (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L)
    (a : Bank) (ha : StoredSource.capacity n p L ≤ a.size) :
    let v := prepare L P a
    StoredSource.capacity n p L ≤ v.1.size ∧
      StoredSource.Saved 0 (P.code.length+1) v.1 0 (translated P).code ∧ v.2 ≤ save n p L := by
  obtain ⟨hw,hs,hc⟩ := StoredNumber.prepare_spec P hl hk ha
  exact ⟨ha.trans_eq hw.size.symm,hs,hc.trans (Nat.add_le_add_left
    (Nat.mul_le_mul hl (Nat.mul_le_mul_left 3 (rates n p hk).1)) _)⟩

def changing (b M L : ℕ) (P : Family n p) (l : ℕ) (u : Bank) :
    Joint.Feed (Site n p) (Bank × Bank × Bank) :=
  fun q d =>
    let T := P q
    let y := prepare L T d.1
    let z := feed n p b M L (T.code.length+1) T.k l u y.1 q d.2
    ⟨z.point,z.opening+y.2,(y.1,z.work)⟩

theorem changing_good {P : Family n p} (w : Rows n p) (hw : ∀ i, Sieve.small M (w i))
    (hi : Image l M w u) (q : PrimeTape.Entry) (hq : q.val ≤ 2^b)
    (hP : Valid N L q.val (P q)) :
    Joint.Good (StoredSource.ready n p b L) (changing b M L P l u)
      (fun i => entry N w i.1 i.2) (overhead l n M p b L (save n p L)) (query l n M p b L) q := by
  intro d hd
  obtain ⟨ha,hs,hc⟩ := prepare_spec (P q) hP.2.2.1 hP.2.2.2 d.1 hd.1
  obtain ⟨he,ht,hv⟩ := good (N := N) (P := P q) (L := L) w hw hi hs q hq hP d.2 hd.2
  exact ⟨⟨ha,he⟩,Nat.add_le_add ht hc,hv⟩

end DyadicRank.StoredPhysical
