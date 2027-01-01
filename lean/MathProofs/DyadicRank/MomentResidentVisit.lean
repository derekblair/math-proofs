import MathProofs.DyadicRank.MomentResidentPair
import MathProofs.DyadicRank.MomentResidentTree

/-! Each recursive result consists only of the tape and a meter.
Both child images are sampled before the parent overwrites the left. -/
noncomputable section
namespace DyadicRank.MomentResident
open MomentChoice (table)
open MomentWire (Cells sample stamp)
open MomentKey (Plan)
open MomentReuse (Keeps)
variable {n k : ℕ}

def merge (k t b : ℕ) (s : Cells) :=
  let z := sample (span k t + span k t) s
  let w := stamp (encode k t (combine k t b z.1)) s
  (w.1,z.2+w.2)

def finish (k t b : ℕ) (x : Cells × ℕ) (next : Cells → Cells × ℕ) :=
  let y := next (x.1.drop (span k t))
  let z := merge k t b (x.1.take (span k t) ++ y.1)
  (z.1,x.2+y.2+2*span k t+z.2)

def visit (k t : ℕ) : Plan n → Cells → Cells × ℕ
  | .tip _, s => stamp (encode k t (Array.replicate (k+1) (min t 1))) s
  | .fork _ S l r, s => finish k t S.card (visit k t l s) (fun u => visit k t r u)

theorem put (k t : ℕ) (x : Array ℕ) (s : Cells) {m : ℕ}
    (hb : span k t ≤ m) (hm : m ≤ s.length) :
    let z := stamp (encode k t x) s
    z.1 = encode k t x ++ s.drop (span k t) ∧ Keeps m s z.1 ∧ z.2 = 3*span k t := by
  have he := encode_size k t x
  have h := he.le.trans (hb.trans hm)
  have hs := MomentWire.stamp_length _ _ h
  have ht := MomentWire.stamp_eq _ _ h
  rw [he] at ht
  have hu : (stamp (encode k t x) s).1 = encode k t x ++ s.drop (span k t) :=
    congrArg Prod.fst ht
  have hv := MomentReuse.replaced he hu hs
  exact ⟨hu,⟨hs,fun i hi => hv.tail i (hb.trans hi)⟩,congrArg Prod.snd ht⟩

theorem merge_spec (t : ℕ) (D : MomentKey.Book n) (S : Finset (MomentKey.Key n))
    (l r : Plan n) (hk : 1 ≤ k) (s : Cells) {m : ℕ}
    (hb : span k t ≤ m) (hm : m ≤ s.length) (u : Cells)
    (hs : s = encode k t (table k t l) ++ (encode k t (table k t r) ++ u)) :
    let z := merge k t S.card s
    z.1 = encode k t (table k t (.fork D S l r)) ++ s.drop (span k t) ∧
      Keeps m s z.1 ∧ z.2 = 9*span k t := by
  have ha := MomentWire.sample_image
    (encode k t (table k t l) ++ encode k t (table k t r)) u
  rw [List.length_append,encode_size,encode_size,List.append_assoc,← hs] at ha
  obtain ⟨hw,ht,hc⟩ := put k t (table k t (.fork D S l r)) s hb hm
  simp only [merge,ha,combine_eq t D S l r hk]
  exact ⟨hw,ht,by rw [hc]; omega⟩

end DyadicRank.MomentResident
