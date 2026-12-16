import Mathproofs.Combinatorics.TernaryContingencyNumeric

namespace TernaryForcedRows
open TernaryContingency TernaryNumericRows
open ExactPairConvolution (dot weighted)
open TernaryCover (bit)

def allow (goal a b : ColorCounts) : Prop :=
  a.1+b.1 ≤ goal.1 ∧ a.2.1+b.2.1 ≤ goal.2.1 ∧ a.2.2+b.2.2 ≤ goal.2.2

instance (g a b : ColorCounts) : Decidable (allow g a b) := by unfold allow; infer_instance

def forced (goal a b : ColorCounts) : ColorCounts :=
  (goal.1-a.1-b.1,goal.2.1-a.2.1-b.2.1,goal.2.2-a.2.2-b.2.2)

theorem columns_iff (g a b c : ColorCounts) :
    columnCounts (a,b,c) = g ↔ allow g a b ∧ c = forced g a b := by
  rcases g with ⟨g₀,g₁,g₂⟩
  rcases a with ⟨a₀,a₁,a₂⟩
  rcases b with ⟨b₀,b₁,b₂⟩
  rcases c with ⟨c₀,c₁,c₂⟩
  simp only [columnCounts,allow,forced,Prod.mk.injEq,Prod.fst,Prod.snd]
  constructor <;> intro h <;> rcases h with ⟨h₀,h₁,h₂⟩ <;> omega

def mass (n : Nat) (z : ColorCounts) : Nat :=
  TernaryMultinomial.multinomial n z.1 z.2.1 z.2.2

theorem mass_zero_missing (n : Nat) (z : ColorCounts) (h : z∉simplex n) :
    mass n z = 0 := by
  rcases z with ⟨a,b,c⟩
  have hn : a+b+c≠n := fun hs => h ((mem_simplex _ _ _ _).mpr hs)
  simp [mass,TernaryMultinomial.multinomial,hn]

theorem dot_map_weighted {α : Type} (ks : List α) (m f : α → Nat) :
    dot (ks.map (fun k => (k,m k))) f = weighted (fun k => m k * f k) ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [dot,weighted,ih]

theorem weighted_singleton {α : Type} [DecidableEq α] (ks : List α) (f : α → Nat)
    (z : α) (hn : ks.Nodup) :
    weighted (fun k => if k=z then f k else 0) ks = if z∈ks then f z else 0 := by
  induction ks with
  | nil => simp [weighted]
  | cons k ks ih =>
    have hh := List.nodup_cons.mp hn
    by_cases he : k=z
    · subst k; simp [weighted,ih hh.2,hh.1]
    · simp [weighted,ih hh.2,he,Ne.symm he]

theorem weighted_numeric_singleton (n : Nat) (z : ColorCounts) (f : ColorCounts → Nat) :
    dot (numericHistogram n) (fun k => if k=z then f k else 0) = mass n z * f z := by
  unfold numericHistogram
  rw [dot_map_weighted]
  have hf : (fun k => TernaryMultinomial.multinomial n k.1 k.2.1 k.2.2 *
      (if k=z then f k else 0)) = (fun k => if k=z then mass n k * f k else 0) := by
    funext k
    by_cases he : k=z <;> simp [he,mass]
  rw [hf,weighted_singleton _ _ _ (simplex_nodup n)]
  by_cases h : z∈simplex n
  · simp [h]
  · simp [h,mass_zero_missing n z h]

theorem collapse_third (r : Nat) (g a b : ColorCounts) (event : CellCounts → Bool) :
    dot (numericHistogram r)
      (fun c => bit (decide (columnCounts (a,b,c) = g) && event (a,b,c))) =
      if allow g a b then mass r (forced g a b) * bit (event (a,b,forced g a b)) else 0 := by
  by_cases h : allow g a b
  · rw [if_pos h]
    have hf : (fun c => bit (decide (columnCounts (a,b,c) = g) && event (a,b,c))) =
        (fun c => if c=forced g a b then bit (event (a,b,c)) else 0) := by
      funext c
      by_cases hc : c=forced g a b
      · subst c
        have he := (columns_iff g a b (forced g a b)).mpr ⟨h,rfl⟩
        simp [he]
      · have he : columnCounts (a,b,c)≠g := fun hh => hc ((columns_iff g a b c).mp hh).2
        simp [he,hc,bit]
    rw [hf,weighted_numeric_singleton]
  · rw [if_neg h]
    have hf : (fun c => bit (decide (columnCounts (a,b,c) = g) && event (a,b,c))) =
        (fun _ : ColorCounts => 0) := by
      funext c
      have he : columnCounts (a,b,c)≠g := fun hh => h ((columns_iff g a b c).mp hh).1
      simp [he,bit]
    rw [hf]
    induction numericHistogram r with
    | nil => rfl
    | cons c cs ih => rcases c with ⟨c,v⟩; simp [dot,ih]

/-- Only the first two rows are enumerated; nonnegative residual column
masses force the third, and its multinomial guard checks the row sum. -/
def twoRowProducts (p q r : Nat) (g : ColorCounts) (event : CellCounts → Bool) : Nat :=
  dot (numericHistogram p) (fun a =>
    dot (numericHistogram q) (fun b =>
      if allow g a b then mass r (forced g a b) * bit (event (a,b,forced g a b)) else 0))

theorem table_fixed_columns (p q r : Nat) (g : ColorCounts) (event : CellCounts → Bool) :
    numericTableProducts p q r (fun m => decide (columnCounts m=g) && event m) =
      twoRowProducts p q r g event := by
  simp only [numericTableProducts,twoRowProducts,collapse_third]

theorem count_fixed_columns (c : Word) (g : ColorCounts) (event : ColorCounts → Bool) :
    TernaryCover.count (fun w => decide (wordCounts w=g) && event (wordCounts (differenceWord c w)))
      (TernaryCover.words c.length) =
    twoRowProducts (tally .a c) (tally .b c) (tally .c c) g (event ∘ cyclicCounts) := by
  rw [numeric_count_balanced_differences c (fun x y => decide (x=g) && event y)]
  exact table_fixed_columns _ _ _ _ _

#print axioms table_fixed_columns
#print axioms count_fixed_columns
end TernaryForcedRows

