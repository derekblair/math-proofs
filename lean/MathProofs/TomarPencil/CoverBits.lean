import MathProofs.TomarPencil.UniformNormal

/-! A finite family of sets on a numbered ground set. A packed column
lists the sets covering an object. A row lists its objects in bytes.
The certificate supplies the transpose, checked before use. -/
namespace TomarPencil.Uniform.Cover
open Finset

abbrev Bag := Finset ℕ
abbrev Word := ℕ → ℕ

def cut (v w : ℕ) := v ^^^ (v &&& w)
def unit (i : ℕ) : ℕ := 2^i
def low (n : ℕ) := unit n - 1
def field (data width i : ℕ) := (data >>> (width*i)) &&& low width

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && every p n

theorem every_at {p : ℕ → Bool} {n i} (h : every p n = true) (k : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e.symm ▸ h.1
    exact ih h.2 (by omega)

variable {v w x y p i j k n : ℕ}

theorem cut_bit : (cut v w).testBit i = true ↔ v.testBit i = true ∧ w.testBit i = false := by
  rw [cut,Nat.testBit_xor,Nat.testBit_and]
  cases v.testBit i <;> cases w.testBit i <;> decide

theorem low_bit : (low n).testBit i = true ↔ i < n := by
  rw [low,unit,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

theorem unit_bit : (unit n).testBit i = true ↔ n = i := by
  rw [unit,Nat.testBit_two_pow,decide_eq_true_eq]

theorem disjoint_bit (h : v &&& w = 0) (a : v.testBit k = true) (b : w.testBit k = true) :
    False := by
  have e : (v &&& w).testBit k = true := by rw [Nat.testBit_and,a,b]; rfl
  simp [h] at e

def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, v => (v % 256) :: unpack n (v >>> 8)

def collect (f : Word) : List ℕ → ℕ
  | [] => 0
  | a::t => f a ||| collect f t

theorem collect_bit {f : Word} {l : List ℕ} :
    (collect f l).testBit k = true ↔ ∃ a ∈ l, (f a).testBit k = true := by
  induction l with
  | nil => simp [collect]
  | cons a l ih =>
    rw [collect,Nat.testBit_or,Bool.or_eq_true,ih]
    simp

theorem listed {l : List ℕ} :
    (collect unit l).testBit k = true ↔ k ∈ l := by simp [collect_bit,unit_bit]

def overlap (f : Word) : List ℕ → ℕ
  | [] => 0
  | a::t => (f a &&& collect f t) ||| overlap f t

theorem overlap_of {f : Word} {l : List ℕ} (a : i ∈ l) (b : j ∈ l) (n : i ≠ j)
    (s : (f i).testBit k = true) (t : (f j).testBit k = true) :
    (overlap f l).testBit k = true := by
  induction l with
  | nil => contradiction
  | cons h l ih =>
    rw [overlap,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true]
    rcases List.mem_cons.mp a with rfl|u
    · exact .inl ⟨s,collect_bit.mpr ⟨j,(List.mem_cons.mp b).resolve_left n.symm,t⟩⟩
    rcases List.mem_cons.mp b with rfl|v
    · exact .inl ⟨t,collect_bit.mpr ⟨i,u,s⟩⟩
    exact .inr (ih u v)

theorem overlap_pair {f : Word} {l : List ℕ} (d : l.Nodup)
    (h : (overlap f l).testBit k = true) :
    ∃ i ∈ l, ∃ j ∈ l, i ≠ j ∧ (f i).testBit k = true ∧ (f j).testBit k = true := by
  induction l with
  | nil => simp [overlap] at h
  | cons a l ih =>
    rw [List.nodup_cons] at d
    rw [overlap,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true] at h
    rcases h with ⟨t,r⟩|v
    · obtain ⟨j,b,g⟩ := collect_bit.mp r
      exact ⟨a,by simp,j,List.mem_cons_of_mem _ b,fun e => d.1 (e.symm ▸ b),t,g⟩
    obtain ⟨i,u,j,b,n,t,g⟩ := ih d.2 v
    exact ⟨i,List.mem_cons_of_mem _ u,j,List.mem_cons_of_mem _ b,n,t,g⟩

structure Matrix where
  size : ℕ
  count : ℕ
  row : ℕ → List ℕ
  col : Word

namespace Matrix
variable (M : Matrix)

def foot (i : ℕ) := collect unit (M.row i)
def ban (i : ℕ) := collect M.col (M.row i)

def valid : Bool := every (fun i =>
  (M.row i).all (fun p => decide (p < M.size)) &&
  every (fun p => (((M.col p >>> i) % 2) == ((M.foot i >>> p) % 2))) M.size) M.count

def Valid : Prop := (∀ i < M.count, ∀ p ∈ M.row i, p < M.size) ∧
  ∀ i < M.count, ∀ p < M.size, (M.col p).testBit i = true ↔ p ∈ M.row i

theorem checked (h : M.valid = true) : M.Valid := by
  have t i (a : i < M.count) := Eq.mp (Bool.and_eq_true _ _) (every_at h a)
  constructor
  · exact fun i a p b => of_decide_eq_true (List.all_eq_true.mp (t i a).1 p b)
  intro i a p b
  have e := every_at (t i a).2 b
  rw [beq_iff_eq] at e
  have z (v k : ℕ) : v.testBit k = true ↔ (v >>> k) % 2 = 1 := by
    rw [Nat.mod_two_eq_one_iff_testBit_zero,Nat.testBit_shiftRight,Nat.add_zero]
  rw [z,e,← z,foot,listed]

def Exact (A : Bag) : Prop :=
  (∀ i ∈ A, i < M.count) ∧ ∀ p < M.size, ∃! i, i ∈ A ∧ p ∈ M.row i

variable {M} {A : Bag}

theorem Exact.apart (a : M.Exact A) (u : i ∈ A) (v : j ∈ A) (d : i ≠ j) (h : M.Valid) :
    M.foot i &&& M.foot j = 0 := by
  apply Nat.eq_of_testBit_eq
  intro p
  rw [Nat.testBit_and,Nat.zero_testBit,Bool.eq_false_iff]
  intro t
  obtain ⟨x,y⟩ := Eq.mp (Bool.and_eq_true _ _) t
  have b := listed.mp x
  exact d ((a.2 p (h.1 i (a.1 i u) p b)).unique ⟨u,b⟩ ⟨v,listed.mp y⟩)

theorem Exact.separate (a : M.Exact A) (u : i ∈ A) (v : j ∈ A) (d : i ≠ j) (h : M.Valid) :
    (M.ban i).testBit j = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨p,b,t⟩ := collect_bit.mp e
  have g := h.1 i (a.1 i u) p b
  exact d ((a.2 p g).unique ⟨u,b⟩ ⟨v,(h.2 j (a.1 j v) p g).mp t⟩)

end Matrix
end TomarPencil.Uniform.Cover
