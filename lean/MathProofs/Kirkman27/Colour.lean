import MathProofs.Kirkman27.Triples
import MathProofs.Kirkman27.Design

namespace Kirkman27.Chart

open Rotational

variable {D : Design} (Q : Chart D)

def near (x y : Nat) := D.role (Q.pt x) (Q.pt y) = Q.cl 0

def firstClass (t : Nat) :=
  ordered t = true ∧ ∀ x y, member t x → member t y → x ≠ y → Q.near x y

theorem symmetry {x y : Nat} (h : Q.near x y) : Q.near y x := by
  unfold near at *
  rwa [D.symm]

theorem different {x y : Nat} (hx : x < 27) (hy : y < 27) (e : x ≠ y) :
    Q.pt x ≠ Q.pt y := fun f => e (Q.inj _ _ hx hy f)

theorem together {x y z : Nat} (hx : x < 27) (hy : y < 27) (hz : z < 27)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (a : Q.near x y) (b : Q.near x z) :
    Q.near y z :=
  (D.close _ _ _ (Q.different hx hy xy) (Q.different hx hz xz) (Q.different hy hz yz)
    (Eq.trans a (Eq.symm b))).trans a

theorem infinity {x : Nat} (hx : x < 26) : Q.near 26 x ↔ x%13 = 0 := by
  rw [near,Q.incident x hx]
  exact ⟨Q.diff _ _ (by omega) (by decide), fun e => congrArg _ e⟩

theorem finite_near {x y : Nat} (hx : residual x = true) (hy : y < 27)
    (xy : x ≠ y) (h : Q.near x y) : residual y = true := by
  simp only [residual,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at *
  have absent : ¬ Q.near 26 x := fun e => hx.2 ((Q.infinity hx.1).mp e)
  have v : y < 26 := by
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hy) with rfl|l
    · exact False.elim (absent (Q.symmetry h))
    · exact l
  refine ⟨v,fun e => absent ?_⟩
  exact Q.together hy (by decide) (by omega) (by omega) xy.symm (by omega)
    (Q.symmetry ((Q.infinity v).mpr e)) (Q.symmetry h)

theorem partners {x : Nat} (hx : x < 27) :
    ∃ y z, y < 27 ∧ z < 27 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ∀ w, w < 27 → (w ≠ x ∧ Q.near x w ↔ w = y ∨ w = z) := by
  obtain ⟨a,b,xa,xb,ab,p⟩ := D.partners (Q.pt x) (Q.cl 0)
  obtain ⟨y,hy,rfl⟩ := Q.onto a
  obtain ⟨z,hz,rfl⟩ := Q.onto b
  refine ⟨y,z,hy,hz,fun e => xa (congrArg _ e),fun e => xb (congrArg _ e),
    fun e => ab (congrArg _ e),fun w hw => ?_⟩
  have inj (u : Nat) (hu : u < 27) : Q.pt w = Q.pt u ↔ w = u :=
    ⟨Q.inj _ _ hw hu,fun e => congrArg _ e⟩
  simpa only [near,Ne,inj x hx,inj y hy,inj z hz] using p (Q.pt w)

theorem rowThrough {x : Nat} (hx : residual x = true) : ∃ t, Q.firstClass t ∧ member t x := by
  have v : x < 26 := of_decide_eq_true (Bool.and_eq_true_iff.mp hx).1
  obtain ⟨y,z,hy,hz,xy,xz,yz,f⟩ := Q.partners (x := x) (by omega)
  have a := ((f y hy).mpr (.inl rfl)).2
  have b := ((f z hz).mpr (.inr rfl)).2
  have c := Q.together (by omega) hy hz xy xz yz a b
  obtain ⟨t,ht,e⟩ := arrange hx (Q.finite_near hx hy xy a) (Q.finite_near hx hz xz b) xy xz yz
  refine ⟨t,⟨ht,?_⟩,(e x).mpr (.inl rfl)⟩
  intro i j hi hj ne
  rcases (e i).mp hi with rfl|rfl|rfl <;> rcases (e j).mp hj with rfl|rfl|rfl
  all_goals first | exact False.elim (ne rfl) | assumption | apply Q.symmetry; assumption

theorem vertexBound {t x : Nat} (h : Q.firstClass t) (m : member t x) : x < 26 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp ((read h.1).1 x m)).1

theorem contains {t x y : Nat} (h : Q.firstClass t) (m : member t x)
    (hy : y < 27) (ne : x ≠ y) (e : Q.near x y) : member t y := by
  have vx := Q.vertexBound h m
  obtain ⟨a,b,_,_,_,_,_,f⟩ := Q.partners (x := x) (by omega)
  have sub (w : Nat) (hw : member t w) : w = x ∨ w = a ∨ w = b := by
    by_cases eq : w = x
    · exact .inl eq
    have v := Q.vertexBound h hw
    exact .inr ((f w (by omega)).mp ⟨eq,h.2 _ _ m hw (Ne.symm eq)⟩)
  have v := (f y hy).mp ⟨ne.symm,e⟩
  have i := sub _ (mem_v t (a := 0) (by decide))
  have j := sub _ (mem_v t (a := 1) (by decide))
  have k := sub _ (mem_v t (a := 2) (by decide))
  obtain ⟨_,u,w,_⟩ := read h.1
  unfold member
  omega

theorem same {t u x : Nat} (h : Q.firstClass t) (g : Q.firstClass u)
    (m : member t x) (n : member u x) : t = u := by
  apply sorted h.1 g.1
  intro y
  by_cases e : x = y
  · subst y
    exact iff_of_true m n
  constructor
  · intro v
    exact Q.contains g n (Nat.lt_trans (Q.vertexBound h v) (by decide)) e (h.2 _ _ m v e)
  · intro v
    exact Q.contains h m (Nat.lt_trans (Q.vertexBound g v) (by decide)) e (g.2 _ _ n v e)

end Kirkman27.Chart
