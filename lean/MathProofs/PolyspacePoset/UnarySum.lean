import MathProofs.PolyspacePoset.UnaryLoop

/-! Summing a computed family reuses the multiplication
program. Its body's workspace is above both loop registers. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

def total (n : ℕ) (f : ℕ → ℕ) := ((List.range n).map f).sum

theorem total_succ (n : ℕ) (f : ℕ → ℕ) : total (n+1) f = total n f + f n := by
  simp [total,List.range_succ]

theorem total_bound {n a : ℕ} {f : ℕ → ℕ} (h : ∀ j, j < n → f j ≤ a) :
    total n f ≤ n*a := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total_succ,Nat.succ_mul]
    exact Nat.add_le_add (ih fun j hj => h j (by omega)) (h n (by omega))

theorem total_run {b n t d : ℕ} (tape : Strip) (s : Reg) (z : Source) (g : ℕ → ℕ)
    (h : s (b+1) = 0) (hc : s (b+2) = 0) (lim : ∀ j, j < n → g j ≤ d)
    {q : Prog} (body : ∀ j, j < n → ∀ k, let r := write (write s b j) (b+1) k
      Runs q (layout tape r z) (layout tape (write r (b+2) (g j)) z) t) :
    Runs (productLoop b q) (layout tape (write s b n) z)
      (layout tape (write (write s b 0) (b+1) (total n g)) z)
      (n*(1+(1+(t+(3*d+1))))+1) := by
  let f := fun j => write (write s b j) (b+1) (total n g-total j g)
  have a : f n = write s b n := by
    simp only [f,Nat.sub_self]
    exact same _ _ _ (by simp [h])
  have e : f 0 = write (write s b 0) (b+1) (total n g) := by simp [f,total]
  rw [← a,← e]
  apply count_run (z := fun _ => z) (i := b) f
  · simp [f]
  intro j hj
  refine ⟨by simp [f],?_⟩
  let v := total n g-total (j+1) g
  have c := act_run tape (f (j+1)) z b .down
  have eq : write (f (j+1)) b (Delta.down.act (f (j+1) b)) =
      write (write s b j) (b+1) v := by
    simp only [f,read_other (by omega : b ≠ b+1),read_now,Delta.act,Nat.add_sub_cancel]
    rw [commute _ _ _ (by omega : b+1 ≠ b),overwrite]
  rw [eq] at c
  have m := fold_run tape (write s b j) z (b+1) v (g j) (by rw [read_other (by omega)]; exact hc) true
  have r := Runs.seq c (Runs.seq (body j hj v) m)
  have mono : Monotone (fun i => total i g) := monotone_nat_of_le_succ
    (fun i => by rw [total_succ]; omega)
  have le : total (j+1) g ≤ total n g := mono hj
  rw [show alter true v (g j) = total n g-total j g from
    show total n g-total (j+1) g+g j = total n g-total j g by rw [total_succ] at *; omega] at r
  exact r.more (by have := lim j hj; omega)

variable {X : Type} {W : Scope X} {k : X → ℕ}

theorem Makes.sum (h : Makes W k) (f : X → ℕ → ℕ)
    (body : ∀ b, W.depth ≤ b → Makes (W.bind b k) (fun y => f y.1 y.2.val)) :
    Makes W (fun x => total (k x) (f x)) := by
  obtain ⟨⟨a,pa,la⟩,c⟩ := h
  constructor
  · obtain ⟨d,pd,ld⟩ := (body W.depth le_rfl).1
    exact ⟨_,pa.mul pd,fun x => (total_bound (n := k x) (a := d (W.size x)) (f := f x)
      (fun j hj => ld ⟨x,⟨j,hj⟩⟩)).trans (Nat.mul_le_mul_right _ (la x))⟩
  intro b hb
  obtain ⟨t,pt,p,hp⟩ := c b hb
  obtain ⟨⟨d,pd,ld⟩,cg⟩ := body b hb
  obtain ⟨v,pv,q,hq⟩ := cg (b+2) (Nat.le_succ _)
  have loop := (pa.mul ((Poly.const 1).add ((Poly.const 1).add
    (pv.add (((Poly.const 3).mul pd).add (.const 1)))))).add (.const 1)
  refine ⟨_,(pt.add loop).add (((Poly.const 3).mul (pa.mul pd)).add (.const 1)),
    .seq (.seq p (productLoop b q)) (moveTo (b+1) b true),?_⟩
  intro x s z r
  have hc := r.2 (b+1) (by omega)
  have lim : ∀ j, j < k x → f x j ≤ d (W.size x) := fun j hj => ld ⟨x,⟨j,hj⟩⟩
  have m := total_run (W.tape x) s z (t := v (W.size x)) (q := q) (f x) hc
    (r.2 (b+2) (by omega)) lim
    (fun j hj w => hq ⟨x,⟨j,hj⟩⟩ _ z ((r.bind (k := k) ⟨j,hj⟩).next le_rfl w))
  have w := fold_run (W.tape x) s z b 0 (total (k x) (f x)) hc true
  rw [show alter true 0 (total (k x) (f x)) = total (k x) (f x) from Nat.zero_add _] at w
  exact (Runs.seq (Runs.seq (hp x s z r) m) w).more (Nat.add_le_add
    (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ (la x)) _) _)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3
      ((total_bound lim).trans (Nat.mul_le_mul_right _ (la x)))) _))

end PolyspacePoset.Store.Physical.Builder
