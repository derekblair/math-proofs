import MathProofs.DyadicRank.StoredNetSupply
import MathProofs.DyadicRank.StoredRetainedDouble

/-! Encode a retained field strip as simple formulas. This translation
only reads its two thin arrays and the inverse. It never selects pivots. -/
noncomputable section
namespace DyadicRank.StoredRetained
open Tape.Formula
open StoredBuild (Col Fits Accurate readCols)
open StoredNet (Coeff)
variable {I : Type} {n q b : ℕ}

def literals (I : Type) (b : ℕ) (a : Hier.Strip (Fin n) (ZMod q)) : Col n I :=
  a.map fun u =>
    (fun x => StoredDigit.numeral b (u.1 x).val,fun y => StoredDigit.numeral b (u.2 y).val)

theorem literals_fit (I : Type) (b : ℕ) (a : Hier.Strip (Fin n) (ZMod q)) :
    (literals I b a).length = a.length ∧ Fits (fun _ => 6*b+1) (literals I b a) := by
  refine ⟨List.length_map _,?_⟩
  intro t ht x
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
  exact ⟨⟨StoredDigit.simple _ _,StoredBuild.digit_size _ _⟩,
    StoredDigit.simple _ _,StoredBuild.digit_size _ _⟩

theorem literals_spec [Fact q.Prime] (hq : q ≤ 2^b) {N : Route.Input n}
    {s t : Finset (Fin n)} {a : Hier.Strip (Fin n) (ZMod q)}
    (ha : ∀ x ∈ s, ∀ y ∈ t, Hier.entry a x y = Sparse.edge (ZMod q) N x y)
    (v : I → Coeff q) : Accurate N v s t (literals I b a) := by
  let f := algebraMap (ZMod q) (DualNumber (ZMod q))
  have hd (z : ZMod q) : value v (StoredDigit.numeral b z.val) = f z := by
    rw [StoredDigit.numeral_eq v (z.val_lt.trans_le hq),← map_natCast f,ZMod.natCast_zmod_val]
  have he : readCols v (literals I b a) = Hier.mapStrip f a := by
    simp only [readCols,literals,List.map_map,Function.comp_def,hd,Hier.mapStrip]
  intro x hx y hy
  rw [he,Hier.map_entry,ha x hx y hy]
  simp [Sparse.edge,apply_ite f]

end DyadicRank.StoredRetained
