import MathProofs.DyadicRank.MomentLinkRun

/-! A bucket uses the vertices themselves as nodes. On the last
visit to the smaller bucket link its last vertex directly to
the other head. There is no need to copy either list. -/
namespace DyadicRank.MomentLink
variable {n : ℕ}

abbrev Ptr (n : ℕ) := Option (Fin n)
abbrev Links (n : ℕ) := Fin n → Ptr n

def Path (l : Links n) : Ptr n → List (Fin n) → Prop
  | a, [] => a = none
  | a, x :: xs => a = some x ∧ Path l (l x) xs

theorem stable {l m : Links n} {a : Ptr n} {xs : List (Fin n)} (h : Path l a xs)
    (he : ∀ x ∈ xs, m x = l x) : Path m a xs := by
  induction xs generalizing a with
  | nil => exact h
  | cons x xs ih =>
    rw [Path] at h ⊢
    rw [he x List.mem_cons_self]
    exact ⟨h.1,ih h.2 (fun y hy => he y (List.mem_cons_of_mem _ hy))⟩

abbrev Tags (n : ℕ) := Fin n → Fin n

def trail (l : Links n) (b : Ptr n) (j : Fin n) : ℕ → Ptr n → Tags n → Links n × Tags n × ℕ
  | 0, _, u => (l,u,0)
  | _+1, none, u => (l,u,0)
  | k+1, some x, u =>
    let v := Function.update u x j
    if k = 0 then (Function.update l x b,v,1)
    else
      let w := trail l b j k (l x) v
      (w.1,w.2.1,w.2.2+1)

theorem trail_spec {l : Links n} {a b : Ptr n} {xs ys : List (Fin n)}
    (hx : Path l a xs) (hy : Path l b ys) (hn : xs.Nodup)
    (hd : ∀ z ∈ xs, z ∉ ys) (j : Fin n) (u : Tags n) :
    let w := trail l b j xs.length a u
    w.2 = paint j xs u ∧ (∀ z, z ∉ xs → w.1 z = l z) ∧
      (xs ≠ [] → Path w.1 a (xs ++ ys)) := by
  induction xs generalizing a u with
  | nil => simp [trail,paint]
  | cons x xs ih =>
    rw [Path] at hx
    obtain ⟨rfl,ht⟩ := hx
    obtain ⟨hnot,hn'⟩ := List.nodup_cons.mp hn
    by_cases hnil : xs = []
    · subst xs
      simp only [List.length_cons,List.length_nil,trail,ite_eq_left rfl]
      refine ⟨rfl,?_,fun _ => ?_⟩
      · intro z hz
        exact Function.update_of_ne (fun h => hz (List.mem_cons.mpr (Or.inl h))) _ _
      · rw [List.cons_append,List.nil_append,Path,Function.update_self]
        refine ⟨rfl,stable hy ?_⟩
        intro z hz
        have hz' : z ≠ x := fun h => hd x List.mem_cons_self (h ▸ hz)
        exact Function.update_of_ne hz' _ _
    · have hk : xs.length ≠ 0 := fun h => hnil (List.length_eq_zero_iff.mp h)
      have hd' : ∀ z ∈ xs, z ∉ ys := fun z hz => hd z (List.mem_cons_of_mem _ hz)
      obtain ⟨hw,hu,hp⟩ := ih (u := Function.update u x j) ht hn' hd'
      simp only [List.length_cons,trail,ite_eq_right hk]
      refine ⟨?_,?_,fun _ => ?_⟩
      · exact congrArg (fun z : Tags n × ℕ => (z.1,z.2+1)) hw
      · exact fun z hz => hu z (fun h => hz (List.mem_cons_of_mem _ h))
      · rw [List.cons_append,Path,hu x hnot]
        exact ⟨rfl,hp hnil⟩

end DyadicRank.MomentLink
