import MathProofs.PolyspacePoset.UnaryScope

/-! Composition uses disjoint temporary registers. A product
can be formed by repeated evaluation of its second factor, with
the addition counter and accumulator below that scratch range. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

variable {X : Type} {W : Scope X} {f g : X → ℕ} {s : Reg} {b : ℕ}

theorem restore_two (s : Reg) (b u v : ℕ) (h : s (b+1) = 0) :
    write (write (write s b u) (b+1) 0) b v = write s b v := by
  rw [commute _ u 0 (by omega),same s _ _ h,overwrite]

theorem fold_run (tape : Strip) (s : Reg) (z : Source) (b v w : ℕ) (h : s (b+1) = 0) (up : Bool) :
    Runs (moveTo (b+1) b up) (layout tape (write (write s b v) (b+1) w) z)
      (layout tape (write s b (alter up v w)) z) (3*w+1) := by
  have r := move_to_run tape (write (write s b v) (b+1) w) z (by omega : b+1 ≠ b) up
  rw [read_now,read_other (by omega : b ≠ b+1),read_now,overwrite,restore_two _ _ _ _ h] at r
  exact r.more (by omega)

theorem Makes.combine (hf : Makes W f) (hg : Makes W g) (up : Bool) :
    Makes W (fun x => alter up (f x) (g x)) := by
  obtain ⟨⟨a,pa,la⟩,cf⟩ := hf
  obtain ⟨⟨d,pd,ld⟩,cg⟩ := hg
  refine ⟨⟨_,pa.add pd,?_⟩,?_⟩
  · intro x
    have := la x
    have := ld x
    dsimp only [alter]
    split <;> omega
  intro b hb
  obtain ⟨t,pt,p,hp⟩ := cf b hb
  obtain ⟨v,pv,q,hq⟩ := cg (b+1) (by omega)
  refine ⟨_,(pt.add pv).add (((Poly.const 3).mul pd).add (.const 1)),
    .seq (.seq p q) (moveTo (b+1) b up),?_⟩
  intro x s z r
  exact Runs.seq (Runs.seq (hp x s z r) (hq x _ z (r.next hb (f x))))
    ((fold_run (W.tape x) s z b (f x) (g x) (r.2 _ (by omega)) up).more
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (ld x)) 1))

theorem Makes.add (hf : Makes W f) (hg : Makes W g) : Makes W (fun x => f x+g x) :=
  hf.combine hg true

theorem Makes.sub (hf : Makes W f) (hg : Makes W g) : Makes W (fun x => f x-g x) :=
  hf.combine hg false

def productLoop (b : ℕ) (q : Prog) := Prog.loop (positive b)
  (.seq (actAt b .down) (.seq q (moveTo (b+2) (b+1) true)))

theorem product_run (tape : Strip) {q : Prog} {g t : ℕ} (z : Source) (n : ℕ)
    (h : s (b+1) = 0) (hc : s (b+2) = 0)
    (body : ∀ j k, let r := write (write s b j) (b+1) k
      Runs q (layout tape r z) (layout tape (write r (b+2) g) z) t) :
    Runs (productLoop b q) (layout tape (write s b n) z)
      (layout tape (write (write s b 0) (b+1) (n*g)) z) (n*(1+(1+(t+(3*g+1))))+1) := by
  let f := fun j => write (write s b j) (b+1) ((n-j)*g)
  have a : f n = write s b n := by
    simp only [f,Nat.sub_self,zero_mul]
    exact same _ _ _ (by simp [h])
  have e : f 0 = write (write s b 0) (b+1) (n*g) := by simp [f]
  suffices r : Runs (productLoop b q) (layout tape (f n) z) (layout tape (f 0) z)
      (n*(1+(1+(t+(3*g+1))))+1) by rwa [a,e] at r
  apply count_run (z := fun _ => z) (i := b) f
  · simp [f]
  intro j hj
  refine ⟨by simp [f],?_⟩
  let v := (n-(j+1))*g
  have c := act_run tape (f (j+1)) z b .down
  have eq : write (f (j+1)) b (Delta.down.act (f (j+1) b)) =
      write (write s b j) (b+1) v := by
    simp only [f,read_other (by omega : b ≠ b+1),read_now,Delta.act,Nat.add_sub_cancel]
    rw [commute _ _ _ (by omega : b+1 ≠ b),overwrite]
  rw [eq] at c
  have m := fold_run tape (write s b j) z (b+1) v g (by rw [read_other (by omega)]; exact hc) true
  have r := Runs.seq c (Runs.seq (body j v) m)
  rw [show alter true v g = (n-j)*g from
    show (n-(j+1))*g+g = (n-j)*g by rw [← Nat.succ_mul,show (n-(j+1)).succ = n-j by omega]] at r
  exact r

end PolyspacePoset.Store.Physical.Builder
