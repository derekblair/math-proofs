import MathProofs.DyadicRank.MomentPackedSpace

/-! Relate serial prefix changes to indexed access. In particular
a survey cannot invalidate any later word in a ready snapshot. -/
noncomputable section
namespace DyadicRank.MomentPacked
open Batch (bits)
open MomentReuse (Keeps)
open MomentTrial (width Colour)
open MomentWire (Cells)
open Route (Input)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n k l j : ℕ} {N : Input n} {s t : Cells} {a : Bank}

theorem outside (e : Window l k s.toArray a) : Keeps k s a.toList := by
  have hs : a.toList.length = s.length := by simp [e.size]
  refine ⟨hs,?_⟩
  intro d hd
  refine List.ext_getElem (by rw [List.length_drop,List.length_drop,hs]) ?_
  intro i hi hj
  have h : (a.toList.drop d)[i]? = (s.drop d)[i]? := by
    rw [List.getElem?_drop,List.getElem?_drop]
    simpa using e.same (d+i) (Or.inr (hd.trans (Nat.le_add_right _ _)))
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at h
  exact Option.some.inj h

theorem inside (h : Keeps k s t) : Window 0 k s.toArray t.toArray := by
  refine ⟨by simp [h.size],?_⟩
  intro i hi
  have e := congrArg (fun u : Cells => u[0]?) (h.tail i (by omega))
  simpa [List.getElem?_drop] using e

theorem Ready.retain (r : Ready k N s.toArray) (h : Keeps k s t) : Ready k N t.toArray := by
  have e := inside h
  have hh : k ≤ heads k n := Nat.le_add_right _ _
  have ht : heads k n ≤ atRecords k n := Nat.le_add_right _ _
  refine ⟨?_,?_,?_⟩
  · exact (congrArg tagged (keep (n := n) (w := bits n) (k := k) e (Or.inr le_rfl))).trans r.names
  · rw [keep (n := n) (w := 2*bits n) (k := heads k n) e (Or.inr hh)]
    exact r.counts
  · rw [keep (n := n) (w := width n) (k := atRecords k n) e (Or.inr (hh.trans ht))]
    exact r.issues

def flags (k n j : ℕ) (a : Bank) : Colour n :=
  MomentDensity.choices (see k n a).tag (fun i => (view (heads k n) n (2*bits n) a i).val)
    (fun i => (view (atRecords k n) n (width n) a i).val) j

theorem flags_eq (r : Ready k N a) (hj : j ≤ bits n) :
    flags k n j a = MomentDensity.slate N j := by
  rw [flags,r.names,funext r.counts,funext r.issues]
  exact MomentDensity.choices_eq N hj

end DyadicRank.MomentPacked
