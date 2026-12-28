import MathProofs.HasseJump.ExpressionKey
import MathProofs.HasseTreedepth.Matrices

/-! # Numerical keys in the order used by expression search

Both coordinates use association lists with the first match taking priority.
Reproducing the order of the semantic keys also preserves ties in the search.
-/

namespace HasseJump.Clique.Search.Coded
open HasseTreedepth

variable {X Y A B : Type}

def enumerate (ys : List Y) : List X → List (List (X × Y))
  | [] => [[]]
  | x :: xs => (enumerate ys xs).flatMap fun r => ys.map fun y => (x,y) :: r

private def fetch [DecidableEq X] (z : X) (b : Y) (r : List (X × Y)) (x : X) :=
  ((r.find? fun p => decide (p.1 = x)).getD (z,b)).2

private theorem fetch_cons [DecidableEq X] (z : X) (b y : Y) (r : List (X × Y)) (u x : X) :
    fetch z b ((u,y) :: r) x = if x = u then y else fetch z b r x := by
  by_cases h : x = u
  · subst x
    simp [fetch,List.find?]
  · simp [fetch,List.find?,h,Ne.symm h]

private theorem represent [DecidableEq A] [DecidableEq X] (e : A → X) (inj : Function.Injective e)
    (v : B → Y) (d : Y → B) (inv : ∀ b, d (v b) = b) (z : X) (b : B)
    (bs : List B) (xs : List A) :
    (enumerate (bs.map v) (xs.map e)).map (fun r x => d (fetch z (v b) r (e x))) =
      functions b bs xs := by
  induction xs with
  | nil =>
    change [fun _ : A => d (v b)] = [fun _ => b]
    rw [inv]
  | cons a xs ih =>
    rw [List.map_cons,enumerate,functions,← ih]
    simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
    apply List.flatMap_congr_fun
    intro r
    apply List.map_congr_left
    intro u _
    funext x
    simp only [fetch_cons,inj.eq_iff]
    split
    · exact inv _
    · rfl

abbrev Row := List (ℕ × ℕ) × List ((ℕ × ℕ) × Bool)

def rows (n k : ℕ) : List Row :=
  enumerate (0 :: (List.range k).map Nat.succ) (List.range n) ×ˢ
    enumerate [false,true] (List.range k ×ˢ List.range k)

def shade (a : Row) (x : ℕ) := fetch 0 0 a.1 x

def later (a : Row) (i j : ℕ) := fetch (0,0) false a.2 (i,j)

private def digit {k : ℕ} (c : Option (Fin k)) :=
  (c.map fun i => i.val + 1).getD 0

private def undigit (k : ℕ) : ℕ → Option (Fin k)
  | 0 => none
  | i+1 => if h : i < k then some ⟨i,h⟩ else none

private theorem undigit_digit {k : ℕ} (c : Option (Fin k)) : undigit k (digit c) = c := by
  cases c with
  | none => rfl
  | some i =>
    change undigit k (i.val+1) = some i
    rw [undigit,dif_pos i.isLt]

def decode (n k : ℕ) (a : Row) : Key (Fin n) (Fin k) :=
  (fun x => undigit k (shade a x.val),fun p => later a p.1.val p.2.val)

private theorem digits (k : ℕ) :
    (none :: (List.finRange k).map some).map digit = 0 :: (List.range k).map Nat.succ := by
  rw [← List.map_coe_finRange_eq_range,List.map_cons,List.map_map,List.map_map] <;> rfl

theorem rows_eq (n k : ℕ) :
    (rows n k).map (decode n k) = keys (List.finRange n) (List.finRange k) := by
  have col := represent Fin.val Fin.val_injective digit (undigit k) undigit_digit 0 none
    (none :: (List.finRange k).map some) (List.finRange n)
  rw [digits,List.map_coe_finRange_eq_range] at col
  have inj : Function.Injective (Prod.map (@Fin.val k) (@Fin.val k)) :=
    fun _ _ h => Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  have arcs := represent _ inj id id (fun _ => rfl) (0,0) false [false,true]
    (List.finRange k ×ˢ List.finRange k)
  rw [← List.map_product,List.map_coe_finRange_eq_range] at arcs
  rw [keys,← col,← arcs,List.map_product] <;> rfl

private theorem in_range [DecidableEq X] (z : X) (b : Y) (ys : List Y) (xs : List X)
    {r : List (X × Y)} (m : r ∈ enumerate ys xs) (x : X) :
    fetch z b r x = b ∨ fetch z b r x ∈ ys := by
  induction xs generalizing r with
  | nil =>
    rw [enumerate,List.mem_singleton] at m
    subst r
    exact Or.inl rfl
  | cons u xs ih =>
    rw [enumerate] at m
    obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp m
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    rw [fetch_cons]
    split
    · exact Or.inr hy
    · exact ih ht

/-- Only the first coordinate is needed to read a colour. -/
def paintRows (n k : ℕ) :=
  enumerate (0 :: (List.range k).map Nat.succ) (List.range n)

def paintKey (n k : ℕ) (r : List (ℕ × ℕ)) := (decode n k (r,[])).1

theorem paintRows_eq (n k : ℕ) :
    (paintRows n k).map (paintKey n k) =
      functions none (none :: (List.finRange k).map some) (List.finRange n) := by
  have col := represent Fin.val Fin.val_injective digit (undigit k) undigit_digit 0 none
    (none :: (List.finRange k).map some) (List.finRange n)
  rw [digits,List.map_coe_finRange_eq_range] at col
  exact col

theorem shade_first {n k : ℕ} {a : Row} (ha : a.1 ∈ paintRows n k) (x : Fin n) :
    shade a x.val = (((decode n k a).1 x).map (fun i => i.val+1)).getD 0 := by
  have m := ha
  unfold paintRows at m
  rw [← digits] at m
  have ex : ∃ c : Option (Fin k), digit c = shade a x.val := by
    rcases in_range 0 0 _ _ m x.val with h | h
    · exact ⟨none,h.symm⟩
    · obtain ⟨c,_,e⟩ := List.mem_map.mp h
      exact ⟨c,e⟩
  obtain ⟨c,e⟩ := ex
  change shade a x.val = digit (undigit k (shade a x.val))
  rw [← e,undigit_digit]

theorem shade_eq {n k : ℕ} {a : Row} (ha : a ∈ rows n k) (x : Fin n) :
    shade a x.val = (((decode n k a).1 x).map (fun i => i.val+1)).getD 0 :=
  shade_first (a := a) (k := k) (List.mem_product.mp ha).1 x

end HasseJump.Clique.Search.Coded
