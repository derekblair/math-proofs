import MathProofs.DyadicRank.StoredPadFile

/-! The first row of the two-row binder contains the numbered file.
Reserve the full binder width, but emit only the first row. -/
noncomputable section
namespace DyadicRank.StoredPad
open StoredJet (Site Program)
open StoredNumber (Reg place unplace_place)
open StoredBind (fill fill_run index index_le)
open Tape (Formula run)
open Tape.Formula (File slot value initial)
variable {m p h : ℕ} {I R : Type} [DecidableEq I] [CommRing R]

def space (m p k h : ℕ) := 2*Fintype.card (Reg m p k)+h

theorem prepare (k : ℕ) (hh : 1 ≤ h) {f : Site m p → Formula I}
    (hf : ∀ i, Small h (f i)) (v : I → R)
    (x : File I (space m p k h) → R) (hx : ∀ i, x (.inl i) = v i) :
    let d := space m p k h
    ∃ y : File I d → R,
      (∀ t, run (fill d (initRow k f) (positions (Fintype.card (Reg m p k))) t) x = run t y) ∧
      (∀ i, y (.inl i) = v i) ∧
      y ∘ port (m := m) (p := p) (k := k) I d = initial k (fun i => value v (f i)) := by
  let d := space m p k h
  let D := Fintype.card (Reg m p k)
  have hk (a : StoredBind.Aux D) : index a + (initRow k f a).peak ≤ d := by
    have hs := (StoredSynth.scratch _).trans (init_small k hh hf a).2
    exact Nat.add_le_add (index_le a) ((Nat.le_succ _).trans hs)
  obtain ⟨y,ht,hi,_,he⟩ := fill_run (initRow k f) hk (positions D) (ordered D) x
  refine ⟨y,ht,fun i => (hi i).trans (hx i),?_⟩
  funext i
  have hm : (false,place i) ∈ positions D := List.mem_map.mpr ⟨place i,by simp,rfl⟩
  have hy := he _ hm
  have hv : (fun j => x (.inl j)) = v := funext hx
  rw [hv] at hy
  simp only [index,Bool.false_eq_true,ite_false,Nat.zero_add,initRow,unplace_place] at hy
  refine hy.trans ?_
  cases i with
  | inl i => rfl
  | inr j => exact Int.cast_zero

end DyadicRank.StoredPad
