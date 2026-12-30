import MathProofs.HasseJump.AnnotationInterpreter

/-! # All five instructions preserve the correspondence of frames -/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader
open Binary (Word)
open Slots.Syntax (OpCode)
attribute [local instance] rawFintype

variable {k : ℕ} {b : Book} {l : Labels k}

def Labels.key (l : Labels k) (x : Row (Fin k)) : Key := (l.rid x.1,x.2)

theorem Labels.key_inj (l : Labels k) : Function.Injective l.key :=
  fun _ _ e => Prod.ext (l.inj (congrArg Prod.fst e)) (congrArg (fun z : Key => z.2) e)

theorem square_eq (ks : List (Fin k)) : square (ks.map Fin.val) = area ks := by
  simp only [square,area,List.length_map]

theorem Describes.bits_eq (h : Describes l b) (ks : List (Fin k)) (p : Panel (Fin k)) :
    bits b (ks.map Fin.val) (l.pid p) = cells ks p := by
  change (((ks.map Fin.val) ×ˢ (ks.map Fin.val)).map fun ij =>
    bit b (l.pid p) ij.1 ij.2) = _
  rw [HasseTreedepth.List.map_product,List.map_map]
  exact List.map_congr_left fun ij _ => h.cell p ij.1 ij.2

theorem Describes.choices (h : Describes l b) (ks : List (Fin k)) (w : Word) (o : ℕ) :
    Moves l.pid (literals w o (cells ks) id) (Reader.choices b (ks.map Fin.val) w o) := by
  unfold Moves literals Reader.choices
  refine h.panels.map fun p => ?_
  simp only [h.bits_eq,id_eq]

theorem Describes.merge (h : Describes l b) (ks : List (Fin k)) (w : Word) (o d : ℕ)
    {x y : Frame k} {u v : Sheet} (hx : Moves l.key x u) (hy : Moves l.key y v) :
    Moves l.key (Dense.fork ks w o d x y) (mergeSheets b (ks.map Fin.val) w o d u v) := by
  dsimp only [Dense.fork,panels,mergeSheets]
  rw [square_eq]
  have both := (h.choices ks w o).cross (h.choices ks w (o+area ks)) d
  refine ((hx.cross hy d).cross both d).send fun a => ?_
  exact Prod.ext (h.fork _ _ _ _) rfl

def context (b : Book) (e : Env k) : Context :=
  (b,k,e.1.map Fin.val,e.2)

def Aligned (l : Labels k) (xs : List (Frame k)) (ys : List Sheet) :=
  ∀ i, Moves l.key (xs.getD i []) (ys.getD i [])

variable {xs : List (Frame k)} {ys : List Sheet}

theorem Aligned.nil (l : Labels k) : Aligned l [] [] :=
  by simp [Aligned,List.getD_eq_getElem?_getD,Moves,Copies]

theorem Aligned.tail (s : Aligned l xs ys) : Aligned l xs.tail ys.tail := by
  intro i
  have shift {A : Type} (zs : List (List A)) :
      zs.tail.getD i [] = zs.getD (i+1) [] := by
    cases zs <;> simp [List.getD_eq_getElem?_getD]
  rw [shift,shift]
  exact s _

theorem Aligned.keep (s : Aligned l xs ys) (t : ℕ) :
    Aligned l (rest xs t) (Reader.keep ys t) := by
  unfold rest Reader.keep
  cases decide (t ≤ 1) <;> cases decide (t = 2) <;>
    first | exact s | exact s.tail | exact s.tail.tail

theorem Aligned.cons (s : Aligned l xs ys) {x : Frame k} {y : Sheet}
    (h : Moves l.key x y) : Aligned l (x :: xs) (y :: ys) := by
  intro i
  cases i with
  | zero => exact h
  | succ n => simpa only [List.getD_eq_getElem?_getD,List.getElem?_cons_succ] using s n

variable [NeZero k]

theorem tint_eq (k : ℕ) [NeZero k] (i : ℕ) : tint k i = (colour k i).val := by
  unfold tint colour
  rw [← List.map_coe_finRange_eq_range,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getD_eq_getElem?_getD]
  cases (List.finRange k)[i]? <;> rfl

theorem Describes.propose (h : Describes l b) (e : Env k) (o : ℕ) (a : OpCode)
    (s : Aligned l xs ys) :
    Moves l.key (candidates e (o,xs) a) (Reader.propose (context b e) (o,ys) a) := by
  dsimp only [candidates,Reader.propose,context]
  rw [tint_eq,tint_eq]
  by_cases h0 : a.1 = 0
  · simp only [decide_eq_true h0,Bool.cond_true]
    unfold Moves literals
    refine (Copies.same _).map fun _ => ?_
    exact Prod.ext (Prod.ext h.empty rfl) rfl
  simp only [decide_eq_false h0,Bool.cond_false]
  by_cases h1 : a.1 = 1
  · simp only [decide_eq_true h1,Bool.cond_true]
    unfold Moves literals
    refine (Copies.same _).map fun x => ?_
    exact Prod.ext (Prod.ext (h.leafBit _ x) rfl) rfl
  simp only [decide_eq_false h1,Bool.cond_false]
  by_cases h2 : a.1 = 2
  · simp only [decide_eq_true h2,Bool.cond_true]
    exact h.merge _ _ _ _ (s 1) (s 0)
  simp only [decide_eq_false h2,Bool.cond_false]
  cases decide (a.1 = 3)
  · exact (s 0).send fun _ => Prod.ext (h.link _ _ _) rfl
  · exact (s 0).send fun _ => Prod.ext (h.paint _ _ _) rfl

end HasseJump.Clique.Verifier.Sparse.Dense.Reader
