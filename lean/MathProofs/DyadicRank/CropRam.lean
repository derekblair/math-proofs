import MathProofs.DyadicRank.TensorRam

/-! The cropped square reads the padded result from the bottom of its
frame. The binary lift takes the low bit during the destination write.
The caller can reuse any contents of the frame for the next product. -/
noncomputable section
namespace DyadicRank.Shared.Ram
open SevenProduct SevenWords BufferStack
variable {d z : ℕ}

def extendTo (u : ℕ) (A : View d) : View u := fun a => padded u (A a)

theorem extend_below (u : ℕ) {A : View d} (h : Below z A) : Below z (extendTo u A) := by
  intro a b v e
  exact congrArg (padded u) (h e)

def trim (d : ℕ) (low : Bool) (M : Sq ℕ (4^Nat.clog 4 d)) : Sq ℕ d :=
  let i := Fin.castLE (Nat.le_pow_clog (show 1 < 4 by decide) d)
  let X := M.submatrix i i
  if low then X.map (fun x => x % 2) else X

def cropped (B p t : ℕ) (low : Bool) (T : Bank) (d : ℕ) : Job d :=
  fun A C out z a =>
    let m := Nat.clog 4 d
    let u := 4^m
    let v := tensor B p t T m (extendTo u A) (extendTo u C) z (z+u^2) a
    (store out (fun b => trim d low (load u z b)) v.1,v.2+2*d^2*t)

theorem cropped_spec (B p t : ℕ) (low : Bool) (T : Rank48.Tables) (d : ℕ) :
    Correct (cropped B p t low (bank T) d)
      (fun X Y => trim d low (Rank48.run B p T (Nat.clog 4 d)
        (padded (4^Nat.clog 4 d) X) (padded (4^Nat.clog 4 d) Y)))
      (peak (cropPlan d)) (cropCost B t d) := by
  intro A C out z a ha hc ho hs
  let m := Nat.clog 4 d
  let u := 4^m
  let v := tensor B p t (bank T) m (extendTo u A) (extendTo u C) z (z+u^2) a
  have top : z + peak (cropPlan d) = z+u^2+peak (tensorPlan m) := (add_assoc _ _ _).symm
  have hz : z ≤ z+u^2 := Nat.le_add_right _ _
  obtain ⟨e,tally⟩ := tensor_spec B p t T m (extendTo u A) (extendTo u C) z (z+u^2) a
    (extend_below u (ha.mono hz)) (extend_below u (hc.mono hz)) le_rfl (top.symm.trans_le hs)
  have ev : Change z (z+peak (cropPlan d)) a v.1 :=
    e.changes le_rfl le_rfl top.ge (Nat.le_add_right _ _)
  have hout : out+d^2 ≤ v.1.size := by rw [ev.size]; omega
  obtain ⟨ew,r⟩ := store_spec (z := out) (fun b => trim d low (load u z b)) _ hout
    (fun _ eb => congrArg (trim d low) ((load_eq eb (Or.inr ho)).trans e.2))
  exact ⟨⟨⟨v.1,ev,ew⟩,r⟩,congrArg (· + 2*d^2*t) tally⟩

abbrev Driver := (d : ℕ) → Job d

def driver (S B q t : ℕ) : Driver :=
  let p := if q = 2 then Rank48.auxiliary S else q
  let T := bank (Rank48.generate B p)
  cropped B p t (decide (q = 2)) T

theorem driver_spec (S B q t d : ℕ) :
    Correct (driver S B q t d) (MomentGrid.square S B q) (peak (cropPlan d)) (cropCost B t d) := by
  change Correct (driver S B q t d) (fun X Y => MomentGrid.square S B q X Y)
    (peak (cropPlan d)) (cropCost B t d)
  by_cases h : q = 2
  · simp only [driver,MomentGrid.square,ite_eq_left h,show decide (q = 2) = true by simp [h]]
    exact cropped_spec B (Rank48.auxiliary S) t true (Rank48.generate B (Rank48.auxiliary S)) d
  · simp only [driver,MomentGrid.square,ite_eq_right h,show decide (q = 2) = false by simp [h]]
    exact cropped_spec B q t false (Rank48.generate B q) d

theorem driver_read (S B q t : ℕ) (A C : View d) (out z : ℕ) (a : Mem)
    (ha : Below z A) (hc : Below z C) (ho : out+d^2 ≤ z) (hs : z+peak (cropPlan d) ≤ a.size) :
    let v := driver S B q t d A C out z a
    (load d out v.1,v.2) = prepare S B q t d (A a) (C a) := by
  obtain ⟨e,tally⟩ := driver_spec S B q t d A C out z a ha hc ho hs
  rw [prepare_eq]
  exact Prod.ext e.2 tally

/-- Two row-major inputs, arbitrary old destination contents and at
most eighty extra squares. The field identity includes q = 2. -/
theorem product_spec {S B q : ℕ} [Fact q.Prime] (hq : q ≤ 2^B)
    (hl : searchLimit (S+18) ≤ 2^B) (hd : 0 < d) (hu : d ≤ S)
    (t x y out z : ℕ) (a : Mem) (hx : x+d^2 ≤ z) (hy : y+d^2 ≤ z)
    (ho : out+d^2 ≤ z) (hs : z+80*d^2 ≤ a.size)
    (X Y : Sq (ZMod q) d) (ex : load d x a = words X) (ey : load d y a = words Y) :
    let v := driver S B q t d (load d x) (load d y) out z a
    Produces out z (z+peak (cropPlan d)) a v.1 (words (X*Y)) ∧ v.2 = cropCost B t d := by
  have e := driver_spec S B q t d (load d x) (load d y) out z a (load_below hx)
    (load_below hy) ho ((Nat.add_le_add_left (crop_peak hd) z).trans hs)
  rw [ex,ey,MomentGrid.square_ok hq hl hu] at e
  exact e

end DyadicRank.Shared.Ram
