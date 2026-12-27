import MathProofs.HasseJump.ThinProfiles

/-! # Three column copies for the three positions of a clause

A value v routes to position v % 3 and names block assignment v / 3.
An implication for each candidate u forces position c to carry u if
position zero carries u. Each side can request only its own column.
-/

namespace HasseJump.Thin.Palette

def row (a : ℕ) (f : ℕ → ℕ) := (List.range (a+1)).map f

theorem lookup {a v : ℕ} (f : ℕ → ℕ) (h : v ≤ a) : (row a f).getD v 0 = f v := by
  have hv : v < (List.range (a+1)).length := by rw [List.length_range]; omega
  rw [row,getD_map _ _ hv,List.getElem_range]

def route (j v : ℕ) := 3*j + v%3 + 1

def link (j c u v : ℕ) :=
  bif (decide (v%3 = 0) && !decide (v/3 = u)) ||
      (decide (v%3 = c) && decide (v/3 = u)) then route j v else 0

def copies (g a : ℕ) : Tests :=
  (List.range g ×ˢ (List.range 3 ×ˢ List.range (a+1))).map fun e =>
    row a (link e.1 e.2.1 e.2.2)

variable {g a : ℕ}

def col (j : Fin g) (c : Fin 3) : Fin (3*g) := ⟨3*j.val+c.val,by omega⟩

def assign (w : Fin g → ℕ) (i : Fin (3*g)) :=
  3 * w ⟨i.val/3,by omega⟩ + i.val%3

theorem assign_col (w : Fin g → ℕ) (j : Fin g) (c : Fin 3) :
    assign w (col j c) = 3*w j+c.val := by
  have h : (⟨(col j c).val/3,by simp only [col]; omega⟩ : Fin g) = j := by
    apply Fin.ext
    simp only [col]
    omega
  rw [assign,h]
  simp only [col]
  omega

theorem copies_ok (w : Fin g → ℕ) (small : ∀ i, assign w i ≤ a) :
    Accepts (copies g a) (assign w) := by
  intro t ht
  obtain ⟨⟨j,c,u⟩,mem,rfl⟩ := List.mem_map.mp ht
  simp only [List.mem_product,List.mem_range] at mem
  let b : Fin g := ⟨j,mem.1⟩
  let d : Fin 3 := ⟨c,mem.2.1⟩
  have jb : b.val = j := rfl
  have cd : d.val = c := rfl
  by_cases h : w b = u
  · refine ⟨col b d,?_⟩
    rw [lookup _ (small _),assign_col,link,Bool.cond_eq_ite,if_pos]
    · rw [route,col]
      omega
    · rw [Bool.or_eq_true]
      right
      rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
      constructor <;> omega
  · refine ⟨col b 0,?_⟩
    have zero : (0 : Fin 3).val = 0 := rfl
    rw [lookup _ (small _),assign_col,link,Bool.cond_eq_ite,if_pos]
    · rw [route,col]
      omega
    · rw [Bool.or_eq_true]
      left
      rw [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
      constructor <;> omega

/-- Only the implication with u equal to the first copy's actual
value is needed to read back any of the three copies. -/
theorem copies_agree {v : Fin (3*g) → ℕ} (small : ∀ i, v i ≤ a)
    (ok : Accepts (copies g a) v) (j : Fin g) (c : Fin 3) :
    v (col j c) / 3 = v (col j 0) / 3 := by
  let u := v (col j 0) / 3
  have hu : u < a+1 := by have := small (col j 0); unfold u; omega
  have hm : row a (link j.val c.val u) ∈ copies g a := by
    refine List.mem_map.mpr ⟨(j.val,c.val,u),?_,rfl⟩
    simp only [List.mem_product,List.mem_range]
    exact ⟨j.isLt,c.isLt,hu⟩
  obtain ⟨i,hi⟩ := ok _ hm
  rw [lookup _ (small _),link] at hi
  cases h : ((decide (v i%3 = 0) && !decide (v i/3 = u)) ||
      (decide (v i%3 = c.val) && decide (v i/3 = u))) with
  | false => rw [h,Bool.cond_false] at hi; omega
  | true =>
    rw [h,Bool.cond_true,route] at hi
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    rcases h with ⟨zero,ne⟩ | ⟨pos,eq⟩
    · have same : i = col j 0 := Fin.ext (by change i.val = 3*j.val + 0; omega)
      exact False.elim (ne (congrArg (fun k => v k / 3) same))
    · have same : i = col j c := Fin.ext (by simp only [col]; omega)
      rw [← same]
      exact eq

end HasseJump.Thin.Palette
