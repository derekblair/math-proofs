import MathProofs.HasseJump.ThinCopies

/-! # Signed 3-CNF to thin Hitting Set

A literal (i,s) requests bit s at variable i. Read the first three
positions of each clause. A missing position and an out-of-range
variable are false. There is no restriction on the number of uses of
a variable, or on which variables share a block.
-/

namespace HasseJump.Thin.SAT
open HasseTreedepth Param Palette

abbrev Clause := List (ℕ × ℕ)
abbrev Formula := ℕ × List Clause

def literal (t : Clause) (c : ℕ) := t.getD c (0,2)

def Satisfiable (x : Formula) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i, f i < 2) ∧ ∀ t ∈ x.2, ∃ c : Fin 3,
    (literal t c.val).1 < x.1 ∧ f (literal t c.val).1 = (literal t c.val).2

noncomputable def answer (x : Formula) : Bool := by
  classical
  exact decide (Satisfiable x)

theorem answer_true (x : Formula) : answer x = true ↔ Satisfiable x := by
  classical
  rw [answer,decide_eq_true_eq]

def request (n b : ℕ) (t : Clause) (v : ℕ) :=
  bif decide ((literal t (v%3)).1 < n) &&
      decide (digit 2 (v/3) ((literal t (v%3)).1%b) = (literal t (v%3)).2)
  then route ((literal t (v%3)).1/b) v else 0

def tests (x : Formula) (b g a : ℕ) :=
  copies g a ++ x.2.map fun t => row a (request x.1 b t)

def alphabet (b : ℕ) := 3 * 2^b - 1

variable {x : Formula} {b g : ℕ}

private theorem pack_bit {f : ℕ → ℕ} (hf : ∀ i, f i < 2) (hb : 0 < b) (i : ℕ) :
    digit 2 (numOf 2 b (fun k => f (k + b*(i/b)))) (i%b) = f i := by
  rw [digit_numOf (by decide : 0 < 2) b (fun k => f (k + b*(i/b)))
    (fun k => hf (k + b*(i/b))) (Nat.mod_lt i hb),Nat.mod_add_div]

theorem emit (hb : 0 < b) (room : x.1 ≤ g*b) (h : Satisfiable x) :
    Possible (3*g) (alphabet b) (tests x b g (alphabet b)) := by
  obtain ⟨f,hf,ok⟩ := h
  let w := fun j : Fin g => numOf 2 b (fun k => f (k+b*j.val))
  have small (i : Fin (3*g)) : Palette.assign w i ≤ alphabet b := by
    have bound (j : Fin g) : w j < 2^b :=
      numOf_lt (by decide : 0 < 2) b (fun k => f (k+b*j.val)) (fun k => hf (k+b*j.val))
    unfold Palette.assign alphabet
    have := bound ⟨i.val/3,by omega⟩
    omega
  refine ⟨Palette.assign w,small,?_⟩
  intro s hs
  rcases List.mem_append.mp hs with left | right
  · exact copies_ok w small s left
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp right
  obtain ⟨c,lt,eq⟩ := ok t ht
  let i := (literal t c.val).1
  let j : Fin g := ⟨i/b,(Nat.div_lt_iff_lt_mul hb).mpr (lt.trans_le room)⟩
  refine ⟨col j c,?_⟩
  have low : (3*w j+c.val)%3 = c.val := by omega
  have high : (3*w j+c.val)/3 = w j := by omega
  have read : digit 2 (w j) (i%b) = (literal t c.val).2 := (pack_bit hf hb i).trans eq
  rw [lookup _ (small _),assign_col,request]
  have active : (decide (i < x.1) && decide (digit 2 (w j) (i%b) =
      (literal t c.val).2)) = true := by
    rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨lt,read⟩
  rw [low,high]
  change (bif decide (i < x.1) && decide (digit 2 (w j) (i%b) = (literal t c.val).2)
    then route (i/b) (3*w j+c.val) else 0) = (col j c).val+1
  rw [active,Bool.cond_true,route,low]
  rfl

private def readBack (v : Fin (3*g) → ℕ) (b i : ℕ) : ℕ :=
  if h : i/b < g then digit 2 (v (col ⟨i/b,h⟩ 0) / 3) (i%b) else 0

theorem recover {a : ℕ} (h : Possible (3*g) a (tests x b g a)) : Satisfiable x := by
  obtain ⟨v,small,ok⟩ := h
  have same := copies_agree small (fun t ht => ok t (List.mem_append_left _ ht))
  refine ⟨readBack v b,fun i => ?_,?_⟩
  · unfold readBack
    split
    · exact digit_lt (by decide) _ _
    · decide
  intro t ht
  obtain ⟨k,hk⟩ := ok (row a (request x.1 b t))
    (List.mem_append_right _ (List.mem_map.mpr ⟨t,ht,rfl⟩))
  rw [lookup _ (small _),request] at hk
  let c : Fin 3 := ⟨v k % 3,Nat.mod_lt _ (by decide)⟩
  let l := literal t c.val
  change (bif decide (l.1 < x.1) && decide (digit 2 (v k/3) (l.1%b) = l.2)
    then route (l.1/b) (v k) else 0) = k.val+1 at hk
  rw [Bool.cond_eq_ite] at hk
  split at hk
  · rename_i active
    rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at active
    rw [route] at hk
    have fits : l.1/b < g := by omega
    let j : Fin g := ⟨l.1/b,fits⟩
    have atCol : col j c = k := Fin.ext (by change 3*(l.1/b)+v k%3 = k.val; omega)
    have agree := same j c
    rw [atCol] at agree
    refine ⟨c,active.1,?_⟩
    change readBack v b l.1 = l.2
    rw [readBack,dite_eq_left fits]
    change digit 2 (v (col j 0)/3) (l.1%b) = l.2
    rw [← agree]
    exact active.2
  · omega

theorem reduce (hb : 0 < b) (room : x.1 ≤ g*b) :
    Satisfiable x ↔ ∃ z < (3*g+1)^alphabet b,
      (job (3*g) (alphabet b) (tests x b g (alphabet b)) z).answer = true :=
  (show Satisfiable x ↔ Possible (3*g) (alphabet b) (tests x b g (alphabet b))
    from ⟨emit hb room,recover⟩).trans (possible_iff _ _ _)

end HasseJump.Thin.SAT
