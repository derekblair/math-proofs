import MathProofs.HasseJump.AnnotationDenseGrid
import MathProofs.HasseJump.AnnotationRouteTape

/-! # Reading a named expression directly

The input colour list may have repetitions. Each instruction pushes one
packed frame after consuming zero, one or two frames. The offset counts
questions consumed across the entire traversal.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense
open Binary (Word)
open Slots.Syntax (OpCode Tape encode named)
noncomputable section

abbrev Frame (k : ℕ) := Entries (Row (Fin k))
abbrev Stack (k : ℕ) := ℕ × List (Frame k)
abbrev Env (k : ℕ) := List (Fin k) × ℕ × ℕ × Word
abbrev Input (k : ℕ) := ℕ × List (Fin k) × Tape

def area {k : ℕ} (ks : List (Fin k)) := ks.length * ks.length

def delta (m tag : ℕ) :=
  bif decide (tag = 1) then 2 else bif decide (tag = 2) then m+m else 0

def rest {k : ℕ} (fs : List (Frame k)) (tag : ℕ) :=
  bif decide (tag ≤ 1) then fs else
  bif decide (tag = 2) then fs.tail.tail else fs.tail

variable {k : ℕ}

def panels (ks : List (Fin k)) (w : Word) (o d : ℕ) :=
  cross d (literals w o (cells ks) id) (literals w (o + area ks) (cells ks) id)

def fork (ks : List (Fin k)) (w : Word) (o d : ℕ) (l r : Frame k) :=
  send (cross d (cross d l r) (panels ks w o d)) joinRows

theorem models_fork {ks : List (Fin k)} {n : ℕ} {l r : Term (Fin n) (Fin k)}
    {d o : ℕ} {w : Word} {x y : Frame k}
    (left : Models d x (table ks l) (w.drop o))
    (right : Models d y (table ks r) (w.drop (o + (table ks l).width))) :
    Models d (fork ks w (o + (table ks l).width + (table ks r).width) d x y)
      (table ks (.fork l r)) (w.drop o) := by
  let m := panel ks
  let z := o + (table ks l).width + (table ks r).width
  have one (i : ℕ) : Models d (literals w i (cells ks) id) m (w.drop i) :=
    models_literals d (area ks) w i (cells ks) id
  have a := left.cross (r := table ks r) (ys := y) (by rw [List.drop_drop]; exact right)
  have b : Models d (panels ks w z d) (m.prod m) (w.drop z) :=
    (one z).cross (by rw [List.drop_drop]; exact one (z + area ks))
  have both : Models d (panels ks w z d) (m.prod m)
      ((w.drop o).drop ((table ks l).prod (table ks r)).width) := by
    rw [List.drop_drop]
    change Models d _ _ (w.drop (o + ((table ks l).width + (table ks r).width)))
    rw [← Nat.add_assoc]
    exact b
  exact (a.cross both).send joinRows

variable [NeZero k]

def colour (k : ℕ) [NeZero k] (x : ℕ) := (List.finRange k).getD x 0

theorem colour_val (i : Fin k) : colour k i.val = i := by
  have h : i.val < (List.finRange k).length := by simp
  rw [colour,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
  apply Fin.ext
  simp [List.getElem_finRange]

def candidates (e : Env k) (s : Stack k) (a : OpCode) : Frame k :=
  let i := colour k a.2.1
  let j := colour k a.2.2
  let r := s.2.getD 0 []
  bif decide (a.1 = 0) then literals e.2.2.2 s.1 (fun _ : Unit => [])
    (fun _ => (blank (Fin k),0)) else
  bif decide (a.1 = 1) then literals e.2.2.2 s.1 Counter.leafBits (leaf i) else
  bif decide (a.1 = 2) then fork e.1 e.2.2.2 s.1 e.2.2.1 (s.2.getD 1 []) r else
  bif decide (a.1 = 3) then send r (advance (Term.recode i j) (fun _ _ => false)) else
  send r (advance id (fun u v => decide (u = i ∧ v = j)))

def tick (e : Env k) (s : Stack k) (a : OpCode) : Stack k :=
  (s.1 + delta (area e.1) a.1,
    pack e.2.2.1 (grid (Fin k) e.2.1) (candidates e s a) :: rest s.2 a.1)

theorem scan {ks : List (Fin k)} (all : ∀ i, i ∈ ks) {n : ℕ}
    {t : Term (Fin n) (Fin k)} (valid : t.Valid) (w : Word) (d o : ℕ)
    (fs : List (Frame k)) :
    ∃ x : Frame k, (named t).foldl (tick (ks,n,d,w)) (o,fs) =
      (o + (table ks t).width,x :: fs) ∧ Models d x (table ks t) (w.drop o) := by
  unfold named
  induction t generalizing o fs with
  | empty i =>
    let xs := literals w o (fun _ : Unit => []) (fun _ => ((blank (Fin k),0) : Row (Fin k)))
    refine ⟨pack d (grid (Fin k) n) xs,rfl,pack_table all valid ?_⟩
    exact models_literals d 0 w o (fun _ : Unit => []) (fun _ => (blank (Fin k),0))
  | leaf v i =>
    rw [encode,List.foldl_cons,List.foldl_nil]
    have eq : candidates (ks,n,d,w) (o,fs) (1,i.val,v.val) =
        literals w o Counter.leafBits (leaf i) := by
      simp [candidates,colour_val]
    rw [tick,eq]
    exact ⟨pack d (grid (Fin k) n) (literals w o Counter.leafBits (leaf i)),rfl,
      pack_table all valid (models_literals d 2 w o Counter.leafBits (leaf i))⟩
  | paint i j t ih =>
    obtain ⟨x,eq,h⟩ := ih valid o fs
    rw [encode,List.foldl_append,eq,List.foldl_cons,List.foldl_nil,tick]
    simp only [candidates,colour_val,List.getD_cons_zero]
    let f := advance (Term.recode i j) (fun _ _ => false)
    exact ⟨pack d (grid (Fin k) n) (send x f),rfl,pack_table all valid (h.send f)⟩
  | link i j t ih =>
    obtain ⟨x,eq,h⟩ := ih valid.1 o fs
    rw [encode,List.foldl_append,eq,List.foldl_cons,List.foldl_nil,tick]
    simp only [candidates,colour_val,List.getD_cons_zero]
    let f := advance id (fun u v => decide (u = i ∧ v = j))
    exact ⟨pack d (grid (Fin k) n) (send x f),rfl,pack_table all valid (h.send f)⟩
  | fork l r il ir =>
    obtain ⟨x,lx,hx⟩ := il valid.1 o fs
    obtain ⟨y,ry,hy⟩ := ir valid.2.1 (o + (table ks l).width) (x :: fs)
    rw [encode,List.foldl_append,List.foldl_append,lx,ry,List.foldl_cons,List.foldl_nil]
    let z := o + (table ks l).width + (table ks r).width
    refine ⟨pack d (grid (Fin k) n) (fork ks w z d x y),Prod.ext ?_ rfl,
      pack_table all valid (models_fork hx hy)⟩
    change o + (table ks l).width + (table ks r).width + (area ks + area ks) =
      o + ((table ks l).width + (table ks r).width + (area ks + area ks))
    simp only [Nat.add_assoc]

end
end HasseJump.Clique.Verifier.Sparse.Dense
