import MathProofs.HasseJump.AnnotationDenseAnswer

/-! # Reindexing a dense calculation

The numerical interpreter may enumerate the finite domains in any order.
Test the whole entry, including the word, so crossing two lists does not
require an assumption about the precision of intermediate products.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader
open Binary (Word value)

variable {A B C D : Type} {f : A → B} {g : C → D}

def Copies (f : A → B) (xs : List A) (ys : List B) : Prop :=
  ∀ t : B → ℕ, (ys.map t).sum = (xs.map fun a => t (f a)).sum

theorem Copies.image (f : A → B) (xs : List A) : Copies f xs (xs.map f) := by
  intro t
  simp only [List.map_map,Function.comp_def]

theorem Copies.same (xs : List A) : Copies id xs xs := fun _ => rfl

theorem Copies.map {xs : List A} {ys : List B} (h : Copies f xs ys)
    {p : A → C} {q : B → D} (eq : ∀ a, q (f a) = g (p a)) :
    Copies g (xs.map p) (ys.map q) := by
  intro t
  rw [List.map_map,List.map_map,h (t ∘ q)]
  simp only [Function.comp_def,eq]

private theorem sum_pairs (xs : List A) (ys : List B) (t : A × B → ℕ) :
    ((xs.product ys).map t).sum =
      (xs.map fun a => (ys.map fun b => t (a,b)).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.product,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,List.map_map,Function.comp_def] at ih ⊢
    rw [ih]

theorem Copies.prod {xs : List A} {ys : List B} {us : List C} {vs : List D}
    (h : Copies f xs ys) (l : Copies g us vs) :
    Copies (fun z => (f z.1,g z.2)) (xs.product us) (ys.product vs) := by
  intro t
  unfold Copies at h l
  rw [sum_pairs,sum_pairs,h]
  simp only [l]

def Moves (f : A → B) (xs : Entries A) (ys : Entries B) : Prop :=
  Copies (fun z => (f z.1,z.2)) xs ys

variable {xs : Entries A} {ys : Entries B}

theorem Moves.send (h : Moves f xs ys) {p : A → C} {q : B → D}
    (eq : ∀ a, q (f a) = g (p a)) :
    Moves g (Dense.send xs p) (Dense.send ys q) := by
  unfold Moves at h ⊢
  unfold Dense.send
  exact Copies.map h (fun a => Prod.ext (eq a.1) rfl)

theorem Moves.cross {us : Entries C} {vs : Entries D}
    (h : Moves f xs ys) (l : Moves g us vs) (d : ℕ) :
    Moves (fun z => (f z.1,g z.2)) (Dense.cross d xs us) (Dense.cross d ys vs) := by
  unfold Moves at h l ⊢
  unfold Dense.cross
  exact (Copies.prod h l).map (fun _ => rfl)

private theorem collect_mod (d : ℕ) (zs : Entries A) (p : A → Bool) :
    Same d (value (collect d zs p))
      (zs.map fun z => value (bif p z.1 then z.2 else [])).sum := by
  have r := CountWord.reduce d ((zs.map fun z => bif p z.1 then z.2 else []).foldl
    Binary.add [])
  rw [Binary.sum_words,Binary.value,zero_add,List.map_map] at r
  exact r

theorem Moves.collect (h : Moves f xs ys) (d : ℕ) {p : A → Bool} {q : B → Bool}
    (eq : ∀ a, q (f a) = p a) :
    Dense.collect d ys q = Dense.collect d xs p := by
  have l := collect_mod d ys q
  have r := collect_mod d xs p
  unfold Moves Copies at h
  rw [h] at l
  simp only [eq] at l
  refine Slots.Packed.same_word ?_ ?_
  · rw [collect_length,collect_length]
  have small := Binary.low_lt (Dense.collect d xs p) d
  rw [Binary.low,List.take_of_length_le (collect_length _ _ _).le] at small
  exact CountWord.exact_value (Int.ModEq.trans l (Int.ModEq.symm r))
    (collect_length _ _ _).le small

theorem Moves.pack [DecidableEq A] [DecidableEq B] (h : Moves f xs ys)
    (inj : Function.Injective f) (d : ℕ) {us : List A} {vs : List B}
    (keys : Copies f us vs) :
    Moves f (Dense.pack d us xs) (Dense.pack d vs ys) := by
  unfold Moves Dense.pack
  refine keys.map fun a => Prod.ext rfl ?_
  exact h.collect d (p := fun x => decide (x = a)) (q := fun x => decide (x = f a))
    (fun _ => by simp [inj.eq_iff])

end HasseJump.Clique.Verifier.Sparse.Dense.Reader
