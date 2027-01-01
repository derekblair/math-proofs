import MathProofs.HasseJump.AnchorFiber
import MathProofs.HasseJump.AnchorCost

/-! # Serializing a finite family of named interval items

The enumeration numbers items, including distinct items with equal
triples. Only the first K prefix sums enter the padding. In particular,
the sentinel K cannot contribute to these sums.
-/

namespace HasseJump.AnchorOrder

structure Family (K : ℕ) (E : Type) where
  src : E → Fin K
  dst : E → Option (Fin K)
  d : E → ℕ

namespace Family
variable {K m : ℕ} {E : Type} (F : Family K E) (r : E ≃ Fin m) (p T : ℕ)

def Forward := ∀ e j, F.dst e = some j → F.src e < j

def upper (e : E) := ((F.dst e).map Fin.val).getD K

def row (e : E) : Item := ((F.src e).val,F.upper e,F.d e)

def request : Request := (K,p,T,(List.finRange m).map fun j => F.row (r.symm j))

def data := expand (F.request r p T)

theorem cutoff_data : cutoff (F.data r p T) = K + m := by
  rw [data,cutoff_expand]
  simp [request]

theorem row_at (e : E) :
    (F.request r p T).2.2.2.getD (r e).val (0,0,0) = F.row e := by
  have h : (r e).val < (F.request r p T).2.2.2.length := by simp [request]
  rw [List.getD_eq_getElem _ _ h]
  simp only [request,List.getElem_map,List.getElem_finRange]
  exact congrArg F.row (r.symm_apply_apply e)

theorem window_at (e : E) :
    window (F.data r p T) (K + (r e).val) = ((F.src e).val,F.upper e) := by
  have h : (r e).val < (F.data r p T).2.1.length := by simp [data,expand,request]
  rw [window,show (F.data r p T).1 = K from rfl,Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ h]
  simp only [data,expand,request,List.getElem_map,List.getElem_finRange]
  exact congrArg (fun j => ((F.src j).val,F.upper j)) (r.symm_apply_apply e)

theorem exit_iff (h : F.Forward) (e : E) (j : Fin K) :
    (F.src e).val < j.val ∧ F.upper e = j.val ↔ F.dst e = some j := by
  cases eq : F.dst e with
  | none =>
    have ne : K ≠ j.val := Ne.symm (ne_of_lt j.isLt)
    simp [upper,eq,ne]
  | some i =>
    have lt : (F.src e).val < i.val := h e i eq
    simp only [upper,eq,Option.map_some,Option.getD_some,Option.some.injEq]
    exact ⟨fun a => Fin.ext a.2,fun a => a ▸ ⟨lt,rfl⟩⟩

variable [Fintype E]

/-- Prefix mass at genuine destinations, as an integer. -/
noncomputable def cumulative (t : ℕ) : ℤ := by
  classical
  exact ∑ e, if ∃ i : Fin K, F.dst e = some i ∧ i.val ≤ t then (F.d e : ℤ) else 0

noncomputable def pad : ℕ → ℤ
  | 0 => (p : ℤ) - T - 1 - F.cumulative 0
  | j+1 => (p : ℤ) - 1 - (F.cumulative (j+1) - F.cumulative j)

theorem beta_eq {t : ℕ} (ht : t < K) :
    (beta (F.request r p T).2.2.2 t : ℤ) = F.cumulative t := by
  classical
  let g := fun e => bif decide (F.upper e ≤ t) then F.d e else 0
  have total : beta (F.request r p T).2.2.2 t = ∑ e, g e := by
    rw [← r.symm.sum_comp g,HasseTreedepth.FinEnum.sum_univ_eq,
      HasseTreedepth.FinEnum.toList_fin]
    simp only [beta,request,List.map_map,Function.comp_def,row,g]
  rw [total,Nat.cast_sum,cumulative]
  apply Finset.sum_congr rfl
  intro e _
  cases eq : F.dst e with
  | none => simp [g,upper,eq,Nat.not_le.mpr ht]
  | some i =>
    by_cases le : i.val ≤ t <;> simp [g,upper,eq,le]

theorem padding_at (i : Fin K) :
    padding (F.request r p T) i.val = (F.pad p T i.val).toNat := by
  rcases i with ⟨i,hi⟩
  change padding (F.request r p T) i = (F.pad p T i).toNat
  cases i with
  | zero =>
    rw [padding_eq,ite_eq_left rfl,ite_eq_left rfl,sub_zero,F.beta_eq r p T hi,pad]
    change ((p : ℤ) - 1 - T - F.cumulative 0).toNat = _
    omega
  | succ j =>
    rw [padding_eq,ite_eq_right (Nat.succ_ne_zero j),ite_eq_right (Nat.succ_ne_zero j),
      sub_zero,Nat.add_sub_cancel,F.beta_eq r p T hi,
      F.beta_eq r p T (Nat.lt_of_succ_lt hi)]
    rfl

end Family
end HasseJump.AnchorOrder
