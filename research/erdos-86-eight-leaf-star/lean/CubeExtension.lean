import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CubeExtension

abbrev Vertex (n : Nat) := Fin n → Bool
def flip {n : Nat} (x : Vertex n) (i : Fin n) : Vertex n :=
  fun j => if j = i then !x j else x j
def bit (a : Bool) : ZMod 2 := if a then 1 else 0
def initialParity {n : Nat} (x : Vertex n) (i : Fin n) : ZMod 2 :=
  ∑ j : Fin n, if j < i then bit (x j) else 0

theorem one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

theorem bit_not (a : Bool) : bit (!a) = bit a + 1 := by
  cases a <;> decide

theorem prefix_flip {n : Nat} (x : Vertex n) (i k : Fin n) :
    initialParity (flip x k) i = initialParity x i + (if k < i then 1 else 0) := by
  have H (j : Fin n) :
      (if j < i then bit (flip x k j) else 0) =
        (if j < i then bit (x j) else 0) + (if j = k ∧ k < i then 1 else 0) := by
    by_cases h : j = k
    · subst j
      by_cases l : k < i <;> simp [flip, l, bit_not]
    · simp [flip, h]
  unfold initialParity
  rw [Finset.sum_congr rfl (fun j _ => H j), Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ h
    simp [h]
  · simp

def restrict {m n : Nat} (hm : m ≤ n) (x : Vertex n) : Vertex m :=
  fun j => x (Fin.castLE hm j)

def extended {m n : Nat} (hm : m ≤ n) (original : Vertex m → Fin m → Bool)
    (x : Vertex n) (i : Fin n) : Bool :=
  if h : i.val < m then original (restrict hm x) ⟨i.val, h⟩ else decide (initialParity x i = 0)

theorem restrict_flip_new {m n : Nat} (hm : m ≤ n) (x : Vertex n) (i : Fin n)
    (hi : m ≤ i.val) : restrict hm (flip x i) = restrict hm x := by
  funext j
  have hne : Fin.castLE hm j ≠ i := by
    intro e
    have hh : j.val = i.val := congrArg (fun z : Fin n => z.val) e
    exact Nat.not_lt_of_ge hi (hh ▸ j.isLt)
  simp [restrict, flip, hne]

theorem restrict_flip_old {m n : Nat} (hm : m ≤ n) (x : Vertex n) (i : Fin m) :
    restrict hm (flip x (Fin.castLE hm i)) = flip (restrict hm x) i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [restrict, flip]
  · have hne : Fin.castLE hm j ≠ Fin.castLE hm i := by
      intro e
      apply h
      apply Fin.ext
      exact congrArg (fun z : Fin n => z.val) e
    simp [restrict, flip, h, hne]

theorem new_flip_later {m n : Nat} (hm : m ≤ n) (base : Vertex m → Fin m → Bool)
    (x : Vertex n) (i k : Fin n) (hi : m ≤ i.val) (h : i ≤ k) :
    extended hm base (flip x k) i = extended hm base x i := by
  have h' : ¬ k < i := not_lt.mpr h
  simp [extended, Nat.not_lt.mpr hi, prefix_flip, h']

theorem new_flip_earlier {m n : Nat} (hm : m ≤ n) (base : Vertex m → Fin m → Bool)
    (x : Vertex n) (i k : Fin n) (hi : m ≤ i.val) (h : k < i) :
    extended hm base (flip x k) i = !extended hm base x i := by
  have z : ∀ a : ZMod 2, decide (a + 1 = 0) = !decide (a = 0) := by decide
  simp [extended, Nat.not_lt.mpr hi, prefix_flip, h, z]

def face {n : Nat} (e : Vertex n → Fin n → Bool) (x : Vertex n) (i j : Fin n) :
    Bool × Bool × Bool × Bool :=
  (e x i, e (flip x j) i, e x j, e (flip x i) j)

def oddFace (s : Bool × Bool × Bool × Bool) : Bool :=
  (s.1 ^^ s.2.1) ^^ (s.2.2.1 ^^ s.2.2.2)

theorem equal_toggle_odd (a b : Bool) :
    oddFace (a,a,b,!b) = true := by cases a <;> cases b <;> decide

theorem face_odd_with_new {m n : Nat} (hm : m ≤ n) (base : Vertex m → Fin m → Bool)
    (x : Vertex n) (i j : Fin n) (hij : i < j) (hj : m ≤ j.val) :
    oddFace (face (extended hm base) x i j) = true := by
  have e1 : extended hm base (flip x j) i = extended hm base x i := by
    by_cases hi : i.val < m
    · simp [extended, hi, restrict_flip_new hm x j hj]
    · exact new_flip_later hm base x i j (Nat.le_of_not_gt hi) (le_of_lt hij)
  unfold face
  rw [e1, new_flip_earlier hm base x j i hj hij]
  exact equal_toggle_odd _ _


def Sym {n : Nat} (e : Vertex n → Fin n → Bool) : Prop :=
  ∀ x i, e (flip x i) i = e x i

def SquareFree {n : Nat} (e : Vertex n → Fin n → Bool) : Prop :=
  ∀ x i j, i < j → face e x i j ≠ (true,true,true,true)

def Saturated {n : Nat} (e : Vertex n → Fin n → Bool) : Prop :=
  ∀ x i, e x i = false →
    ∃ j, j ≠ i ∧ e (flip x j) i = true ∧ e x j = true ∧ e (flip x i) j = true

theorem old_edge {m n : Nat} (hm : m ≤ n) (base : Vertex m → Fin m → Bool)
    (x : Vertex n) (i : Fin m) :
    extended hm base x (Fin.castLE hm i) = base (restrict hm x) i := by
  simp [extended, i.isLt]

theorem extension_sym {m n : Nat} (hm : m ≤ n) (base : Vertex m → Fin m → Bool)
    (hs : Sym base) : Sym (extended hm base) := by
  intro x i
  by_cases hi : i.val < m
  · let i₀ : Fin m := ⟨i.val, hi⟩
    have eq : Fin.castLE hm i₀ = i := Fin.ext rfl
    rw [← eq, old_edge, old_edge, restrict_flip_old]
    exact hs _ _
  · exact new_flip_later hm base x i i (Nat.le_of_not_gt hi) (le_refl i)

theorem extension_free {m n : Nat} (hm : m ≤ n) (base : Vertex m → Fin m → Bool)
    (hf : SquareFree base) : SquareFree (extended hm base) := by
  intro x i j ij
  by_cases hj : j.val < m
  · have hi : i.val < m := lt_trans ij hj
    let i₀ : Fin m := ⟨i.val,hi⟩
    let j₀ : Fin m := ⟨j.val,hj⟩
    have ei : Fin.castLE hm i₀ = i := Fin.ext rfl
    have ej : Fin.castLE hm j₀ = j := Fin.ext rfl
    rw [← ei, ← ej]
    unfold face
    rw [old_edge, old_edge, old_edge, old_edge, restrict_flip_old, restrict_flip_old]
    exact hf _ i₀ j₀ ij
  · intro H
    have HH := face_odd_with_new hm base x i j ij (Nat.le_of_not_gt hj)
    rw [H] at HH
    contradiction

theorem extension_saturated {m n : Nat} (hm : m ≤ n) (base : Vertex m → Fin m → Bool)
    (hbase : Saturated base) (hmin : ∀ x, ∃ j, base x j = true) :
    Saturated (extended hm base) := by
  intro x i miss
  by_cases hi : i.val < m
  · let i₀ : Fin m := ⟨i.val, hi⟩
    have e : Fin.castLE hm i₀ = i := Fin.ext rfl
    rw [← e, old_edge] at miss
    obtain ⟨j, hne, a, b, c⟩ := hbase _ _ miss
    refine ⟨Fin.castLE hm j, ?_, ?_, ?_, ?_⟩
    · intro H
      apply hne
      exact Fin.ext (congrArg (fun z : Fin n => z.val) (H.trans e.symm))
    · rw [← e, old_edge, restrict_flip_old]
      exact a
    · rw [old_edge]
      exact b
    · rw [← e, old_edge, restrict_flip_old]
      exact c
  · obtain ⟨j, a⟩ := hmin (restrict hm x)
    have hi' : m ≤ i.val := Nat.le_of_not_gt hi
    have hj : Fin.castLE hm j < i := show j.val < i.val from lt_of_lt_of_le j.isLt hi'
    refine ⟨Fin.castLE hm j, ne_of_lt hj, ?_, ?_, ?_⟩
    · rw [new_flip_earlier hm base x i _ hi' hj, miss]
      rfl
    · rw [old_edge]
      exact a
    · rw [old_edge, restrict_flip_new hm x i hi']
      exact a

#print axioms face_odd_with_new
#print axioms extension_sym
#print axioms extension_free
#print axioms extension_saturated
end CubeExtension
