import MathProofs.TomarPencil.UniformMoments

/-! Write X=i+u, Y=i-u. The three functions q, r and Xq+Yr
have line sums zero. On a line of constant Y this forces q to be
constant. On a line of constant X it forces r to be constant. -/
namespace TomarPencil.Uniform
open Finset Mixed

variable {B : Table} {E : Fifth} {s : Spread} {c : Col} {j : Ix}

def xy (x y : Ix) : Cell := (y-x,2*(x+y))

@[simp] theorem x_coord (x y) : form 2 (xy x y) = x :=
  (by decide : ∀ x y, form 2 (xy x y) = x) x y
@[simp] theorem y_coord (x y) : form 3 (xy x y) = y :=
  (by decide : ∀ x y, form 3 (xy x y) = y) x y

theorem balanced.triple {v : Cell → Ix} (h : balanced v) {a b t : Cell}
    (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t)
    (k : univ \ slice (c,j) = {a,b,t}) : v a + v b + v t = 0 := by
  have total : (∑ z, v z) = 0 := by
    have g (z : Cell) : (if form c z ≠ 0 then v z else 0) +
        (if form c z ≠ 1 then v z else 0) + (if form c z ≠ 2 then v z else 0) =
        v z + v z := by
      rcases three (form c z) with e|e|e <;> simp [e]
    have d : (∑ z ∈ slice (c,0), v z) + (∑ z ∈ slice (c,1), v z) +
        (∑ z ∈ slice (c,2), v z) = 0 := by rw [h,h,h]; decide
    simp only [slice,sum_filter,← sum_add_distrib] at d
    rw [sum_congr rfl (fun z _ => g z),sum_add_distrib] at d
    exact (by decide : ∀ i : Ix, i+i = 0 → i = 0) _ d
  have e := sum_sdiff (f := v) (subset_univ (slice (c,j)))
  rw [total,h,k,sum_insert (by simp [ab,at']),sum_insert (by simp [bt]),sum_singleton,
    add_zero,← add_assoc] at e
  exact e

def OnLine (v : Cell → Ix) (g : Ix → Cell) := v (g 0) + v (g 1) + v (g 2) = 0

theorem balanced.vertical {v : Cell → Ix} (h : balanced v) (x : Ix) : OnLine v (xy x) := by
  apply h.triple (c := 2) (j := x) <;> rcases three x with rfl|rfl|rfl <;> decide

theorem balanced.horizontal {v : Cell → Ix} (h : balanced v) (y : Ix) :
    OnLine v (fun x => xy x y) := by
  apply h.triple (c := 3) (j := y) <;> rcases three y with rfl|rfl|rfl <;> decide

theorem balanced.diagonal {v : Cell → Ix} (h : balanced v) : OnLine v (fun x => xy x x) := by
  apply h.triple (c := 0) (j := 0) <;> decide

theorem first_constant (a : Positive B) (h : Supported B) (x y : Ix) :
    q B (xy x y) = q B (xy 0 y) := by
  have v := (a.third h).horizontal y
  simp only [OnLine,moment,x_coord,y_coord,zero_mul,one_mul] at v

  have k : q B (xy 0 y) = q B (xy 1 y) ∧ q B (xy 0 y) = q B (xy 2 y) := by
    have t := (a.first h).horizontal y
    have w := (a.second h).horizontal y
    unfold OnLine at t w
    have g : y*r B (xy 0 y) + y*r B (xy 1 y) + y*r B (xy 2 y) = 0 := by
      rw [← mul_add,← mul_add,w,mul_zero]
    exact (by decide : ∀ i j k a b c : Ix, i+j+k = 0 → a+b+c = 0 →
      (0+a)+(j+b)+(2*k+c) = 0 → i=j ∧ i=k) _ _ _ _ _ _ t g v
  rcases three x with rfl|rfl|rfl
  · rfl
  · exact k.1.symm
  exact k.2.symm

theorem second_constant (a : Positive B) (h : Supported B) (x y : Ix) :
    r B (xy x y) = r B (xy x 0) := by
  have v := (a.third h).vertical x
  simp only [OnLine,moment,x_coord,y_coord,zero_mul,one_mul] at v
  have k : r B (xy x 0) = r B (xy x 1) ∧ r B (xy x 0) = r B (xy x 2) := by
    have t := (a.second h).vertical x
    have w := (a.first h).vertical x
    unfold OnLine at t w
    have g : x*q B (xy x 0) + x*q B (xy x 1) + x*q B (xy x 2) = 0 := by
      rw [← mul_add,← mul_add,w,mul_zero]
    exact (by decide : ∀ i j k a b c : Ix, i+j+k = 0 → a+b+c = 0 →
      (a+0)+(b+j)+(c+2*k) = 0 → i=j ∧ i=k) _ _ _ _ _ _ t g v
  rcases three y with rfl|rfl|rfl
  · rfl
  · exact k.1.symm
  exact k.2.symm

/-- The nonconstant terms are tY and -tX. -/
def normal (t a b : Ix) : Table := fun z =>
  ⟨true,true,true,a + t * form 3 z,b - t * form 2 z⟩

theorem diagonal_values (f g : Ix → Ix) (a : f 0 + f 1 + f 2 = 0)
    (b : g 0 + g 1 + g 2 = 0)
    (k : (0*f 0+0*g 0)+(1*f 1+1*g 1)+(2*f 2+2*g 2) = 0) :
    ∀ i, f i = f 0 + (f 1-f 0)*i ∧ g i = g 0 - (f 1-f 0)*i := by
  have w : ∀ a b c x y z : Ix, a+b+c = 0 → x+y+z = 0 →
      (0*a+0*x)+(1*b+1*y)+(2*c+2*z) = 0 →
      (a = a + (b-a)*0 ∧ x = x - (b-a)*0) ∧
      (b = a + (b-a)*1 ∧ y = x - (b-a)*1) ∧
      (c = a + (b-a)*2 ∧ z = x - (b-a)*2) := by decide
  have m := w _ _ _ _ _ _ a b k
  intro i
  rcases three i with rfl|rfl|rfl
  · exact m.1
  · exact m.2.1
  exact m.2.2

theorem Positive.normal_form (a : Positive B) (h : Supported B) :
    ∃ t x y, B = normal t x y := by
  let f (i) := q B (xy i i)
  let g (i) := r B (xy i i)
  have k := (a.third h).diagonal
  simp only [OnLine,moment,x_coord,y_coord] at k
  have v := diagonal_values f g (a.first h).diagonal (a.second h).diagonal k
  refine ⟨f 1 - f 0,f 0,g 0,?_⟩
  funext z
  have w : ∃ x y, xy x y = z :=
    ⟨form 2 z,form 3 z,(by decide : ∀ z, xy (form 2 z) (form 3 z) = z) z⟩
  obtain ⟨x,y,rfl⟩ := w
  have p : q B (xy x y) = f y := (first_constant a h x y).trans (first_constant a h y y).symm
  have s : r B (xy x y) = g x := (second_constant a h x y).trans (second_constant a h x x).symm
  have e (d : Law) : d = ⟨d.u,d.w,d.x,d.q,d.r⟩ := rfl
  conv => lhs; rw [e (B (xy x y))]
  change Law.mk (B (xy x y)).u (B (xy x y)).w (B (xy x y)).x (q B (xy x y)) (r B (xy x y)) = _
  rw [(a _).1,(a _).2.1,(a _).2.2,p,s,(v y).1,(v x).2]
  simp only [normal,x_coord,y_coord]

end TomarPencil.Uniform
