import MathProofs.DyadicRank.MomentIsland
import MathProofs.DyadicRank.RemainderTree

/-! A name at each vertex and a list with stored length at each
name. A splice copies just the losing list onto the front of the
winner. Count one name write for each vertex on that list. -/
namespace DyadicRank.MomentLink
variable {n : ℕ}

structure Book (n : ℕ) where
  tag : Fin n → Fin n
  bucket : Fin n → List (Fin n)
  size : Fin n → ℕ

structure Good (t : Book n) : Prop where
  mem : ∀ i x, x ∈ t.bucket i ↔ t.tag x = i
  distinct : ∀ i, (t.bucket i).Nodup
  length : ∀ i, (t.bucket i).length = t.size i

def start (n : ℕ) : Book n := ⟨id,fun i => [i],fun _ => 1⟩

theorem start_good (n : ℕ) : Good (start n) := by
  constructor <;> simp [start]

def paint (j : Fin n) : List (Fin n) → (Fin n → Fin n) → (Fin n → Fin n) × ℕ
  | [], u => (u,0)
  | x :: xs, u =>
    let v := paint j xs (Function.update u x j)
    (v.1,v.2+1)

theorem paint_spec (j : Fin n) (xs : List (Fin n)) (u : Fin n → Fin n) :
    (∀ x, (paint j xs u).1 x = if x ∈ xs then j else u x) ∧
      (paint j xs u).2 = xs.length := by
  induction xs generalizing u with
  | nil => simp [paint]
  | cons a xs ih =>
    obtain ⟨hv,hc⟩ := ih (Function.update u a j)
    refine ⟨fun x => ?_,congrArg (· + 1) hc⟩
    by_cases he : x = a
    · subst x
      simp [paint,hv]
    · simp only [paint,hv,Function.update_of_ne he,List.mem_cons,he,false_or]

def splice (t : Book n) (i j : Fin n) : Book n × ℕ :=
  let v := paint j (t.bucket i) t.tag
  let b := Function.update (Function.update t.bucket i []) j (t.bucket i ++ t.bucket j)
  let d := Function.update (Function.update t.size i 0) j (t.size i + t.size j)
  (⟨v.1,b,d⟩,v.2)

variable {t : Book n} {i j : Fin n}

theorem splice_tag (ht : Good t) (i j x : Fin n) :
    (splice t i j).1.tag x = if t.tag x = i then j else t.tag x := by
  simp only [splice,(paint_spec j (t.bucket i) t.tag).1,ht.mem]

theorem splice_moves (ht : Good t) (i j : Fin n) : (splice t i j).2 = t.size i :=
  (paint_spec j (t.bucket i) t.tag).2.trans (ht.length i)

theorem splice_good (ht : Good t) (h : i ≠ j) : Good (splice t i j).1 := by
  constructor
  · intro b x
    rw [splice_tag ht]
    by_cases hj : b = j
    · subst b
      simp only [splice,Function.update_self,List.mem_append,ht.mem]
      by_cases e : t.tag x = i <;> simp [e]
    · by_cases hi : b = i
      · subst b
        simp only [splice,Function.update_of_ne h,Function.update_self,List.not_mem_nil]
        by_cases e : t.tag x = i
        · rw [ite_eq_left e]; exact iff_of_false id (Ne.symm h)
        · rw [ite_eq_right e]; exact iff_of_false id e
      · simp only [splice,Function.update_of_ne hj,Function.update_of_ne hi,ht.mem]
        by_cases e : t.tag x = i
        · rw [ite_eq_left e,e]; exact iff_of_false (Ne.symm hi) (Ne.symm hj)
        · rw [ite_eq_right e]
  · intro b
    by_cases hj : b = j
    · subst b
      simp only [splice,Function.update_self]
      refine List.nodup_append.mpr ⟨ht.distinct i,ht.distinct j,?_⟩
      intro x hx y hy he
      subst y
      exact h (((ht.mem i x).mp hx).symm.trans ((ht.mem j x).mp hy))
    · by_cases hi : b = i
      · subst b
        simp [splice,h]
      · simp only [splice,Function.update_of_ne hj,Function.update_of_ne hi,ht.distinct]
  · intro b
    by_cases hj : b = j
    · subst b
      simp only [splice,Function.update_self,List.length_append,ht.length]
    · by_cases hi : b = i
      · subst b
        simp [splice,h]
      · simp only [splice,Function.update_of_ne hj,Function.update_of_ne hi,ht.length]

end DyadicRank.MomentLink
