import MathProofs.HasseJump.SlotShadowTape
import MathProofs.HasseJump.SlotPrune

/-! # The stack scan implements the semantic deletion of repeated links -/
namespace HasseJump.Clique.Slots.Syntax.Shadows
open Binary (Word)
open Machine (cell square)
open Extrema (Later pull shadow)
open scoped Classical

variable {V K : Type} {k : ℕ} {c : K → ℕ}

def Represents (k : ℕ) (c : K → ℕ) (F : Later K) (f : Word) : Prop :=
  ∀ a b, cell k f (c a) (c b) = true ↔ F a b

private theorem at_pair (lim : ∀ i, c i < k) (g : ℕ → ℕ → Bool) (a b : K) :
    cell k (square k g) (c a) (c b) = g (c a) (c b) :=
  Machine.relation_square g ⟨c a,lim a⟩ ⟨c b,lim b⟩

variable {F : Later K} {f : Word}

theorem Represents.repaint_eq [DecidableEq K] (h : Represents k c F f) (inj : Function.Injective c)
    (lim : ∀ i, c i < k) (i j : K) :
    Represents k c (pull F (Term.recode i j)) (repaint k f (c i) (c j)) := by
  have eq (x : K) : Term.recode (c i) (c j) (c x) = c (Term.recode i j x) := by
    by_cases e : x = i
    · simp [e,Term.recode]
    · have ne : c x ≠ c i := fun h => e (inj h)
      simp [Term.recode,e,ne]
  intro a b
  rw [repaint,at_pair lim,eq,eq]
  exact h _ _

theorem Represents.insert_eq (h : Represents k c F f) (inj : Function.Injective c)
    (lim : ∀ i, c i < k) (i j : K) :
    Represents k c (shadow F i j) (insertPair k f (c i) (c j)) := by
  intro a b
  rw [insertPair,at_pair lim,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq,h a b,inj.eq_iff,inj.eq_iff]
  rfl

variable [DecidableEq K]

theorem scan_term (inj : Function.Injective c) (lim : ∀ i, c i < k)
    (t : Term V K) :
    ∀ {F : Later K} {f : Word}, Represents k c F f → ∀ (fs : List Word) (out : Tape),
      (anonymous c t).reverse.foldl (step k) (f :: fs,out) =
      (fs,anonymous c (clean t F) ++ out) := by
  unfold anonymous
  induction t with
  | empty i => intros; rfl
  | leaf x i => intros; rfl
  | fork l r il ir =>
    intro F f h fs out
    rw [encode,List.reverse_append,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.foldl_cons,List.foldl_append]
    have move : step k (f :: fs,out) (2,0,0) = (f :: f :: fs,(2,0,0) :: out) := rfl
    rw [move,ir h,il h,clean,encode]
    simp only [List.append_assoc,List.singleton_append]
  | paint i j t ih =>
    intro F f h fs out
    rw [encode,List.reverse_append,List.reverse_singleton,List.singleton_append,List.foldl_cons]
    have move : step k (f :: fs,out) (3,c i,c j) =
        (repaint k f (c i) (c j) :: fs,(3,c i,c j) :: out) := rfl
    rw [move,ih (h.repaint_eq inj lim i j),clean,encode]
    simp only [List.append_assoc,List.singleton_append]
  | link i j t ih =>
    intro F f h fs out
    rw [encode,List.reverse_append,List.reverse_singleton,List.singleton_append,List.foldl_cons]
    have move : step k (f :: fs,out) (4,c i,c j) =
        (insertPair k f (c i) (c j) :: fs,
          bif cell k f (c i) (c j) then out else (4,c i,c j) :: out) := rfl
    rw [move,ih (h.insert_eq inj lim i j),clean]
    by_cases e : F i j
    · rw [ite_eq_left e,(h i j).mpr e,Bool.cond_true]
    · have no := Bool.eq_false_iff.mpr (mt (h i j).mp e)
      rw [ite_eq_right e,no,Bool.cond_false,encode]
      simp only [List.append_assoc,List.singleton_append]

theorem normalize_eq (inj : Function.Injective c) (lim : ∀ i, c i < k)
    (t : Term V K) :
    normalize (k,anonymous c t) = (k,anonymous c (clean t (fun _ _ => False))) := by
  have init : Represents k c (fun _ _ => False) [] := by
    intro a b
    simp only [cell,getD_of_ge (l := ([] : Word)) false
      (Nat.zero_le (c a*k+c b)),Bool.false_eq_true]
  change (k,((anonymous c t).reverse.foldl (step k) ([[]],[])).2) = _
  rw [scan_term inj lim t init,List.append_nil]

end HasseJump.Clique.Slots.Syntax.Shadows
