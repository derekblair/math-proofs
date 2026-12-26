import Std
namespace VarianceFacet

theorem monotone (F x y : Nat) (hxy : x ≤ y) (hyF : y ≤ F) :
    x*(2*F^2+(F-x)^2) ≤ y*(2*F^2+(F-y)^2) := by
  let u := y-x
  let v := F-y
  have ey : y=x+u := by omega
  have ef : F=x+u+v := by omega
  have d1 : F-x=u+v := by omega
  have d2 : F-y=v := by rfl
  have e : y*(2*F^2+(F-y)^2) =
      x*(2*F^2+(F-x)^2)+u*(2*x^2+3*x*u+2*x*v+2*u^2+4*u*v+3*v^2) := by
    rw [d1,d2,ey,ef]
    grind
  omega

theorem varianceBound (F G M A B V : Nat)
    (hM : 0 < M) (ratio : 40*G ≤ 41*F)
    (refined : M*(F^2+V) ≤ 2*F*A)
    (upper : B ≤ G*M) (bad : 2*A ≤ B) : 40*V ≤ F^2 := by
  have h1 := Nat.mul_le_mul_left F bad
  have h2 := Nat.mul_le_mul_left F upper
  have h3 := Nat.mul_le_mul_right (F*M) ratio
  have h4 : M*(F^2+V) ≤ F*G*M := by grind
  have h5 := Nat.mul_le_mul_left 40 h4
  have h6 : M*(40*V) ≤ M*F^2 := by grind
  exact Nat.le_of_mul_le_mul_left h6 hM

theorem closeM (F G M A B : Nat)
    (hF : 0 < F) (hM : 0 < M) (hMF : M ≤ F) (ratio : 40*G ≤ 41*F)
    (moment : 2*F^2*M+M*(F-M)^2 ≤ 4*F*A)
    (upper : B ≤ G*M) (bad : 2*A ≤ B) : 31*F ≤ 40*M := by
  have h1 := Nat.mul_le_mul_left (2*F) bad
  have h2 := Nat.mul_le_mul_left (2*F) upper
  have h3 := Nat.mul_le_mul_right (2*F*M) ratio
  have h4 : 2*F^2*M+M*(F-M)^2 ≤ 2*F*G*M := by grind
  have h5 := Nat.mul_le_mul_left 40 h4
  have h6 : M*(20*(F-M)^2) ≤ M*F^2 := by grind
  have h7 := Nat.le_of_mul_le_mul_left h6 hM
  apply Nat.le_of_not_gt
  intro h
  have d : 9*F < 40*(F-M) := by omega
  have sq := Nat.pow_le_pow_left (Nat.le_of_lt d) 2
  rw [Nat.mul_pow, Nat.mul_pow] at sq
  have sq20 := Nat.mul_le_mul_left 20 sq
  have h8 := Nat.mul_le_mul_left 1600 h7
  have impossible : 1620*F^2 ≤ 1600*F^2 := by grind
  exact (by decide : ¬ (1620 ≤ 1600)) (Nat.le_of_mul_le_mul_right impossible (Nat.pow_pos hF))

theorem capUpper (F G D V : Nat) (hF : 0 < F) (hG : 0 < G)
    (var : 40*V ≤ F^2)
    (cov : (D-F*G)^2 ≤ G^2*V) : 25*D ≤ 29*(F*G) := by
  apply Nat.le_of_not_gt
  intro h
  have hd : 4*(F*G) < 25*(D-F*G) := by omega
  have sq := Nat.pow_le_pow_left (Nat.le_of_lt hd) 2
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow] at sq
  have sq40 := Nat.mul_le_mul_left 40 sq
  have cv := Nat.mul_le_mul_left (40*625) cov
  have vv := Nat.mul_le_mul_left (625*G^2) var
  have impossible : 640*(F^2*G^2) ≤ 625*(F^2*G^2) := by grind
  have pos : 0 < F^2*G^2 := Nat.mul_pos (Nat.pow_pos hF) (Nat.pow_pos hG)
  exact (by decide : ¬ (640 ≤ 625)) (Nat.le_of_mul_le_mul_right impossible pos)

theorem nearTie (F G M A B V : Nat)
    (hF : 0 < F) (hG : 0 < G) (hM : 0 < M) (hMF : M ≤ F)
    (ratio : 40*G ≤ 41*F)
    (moment : 2*F^2*M+M*(F-M)^2 ≤ 4*F*A)
    (refined : M*(F^2+V) ≤ 2*F*A)
    (upper : B ≤ G*M)
    (cov : (A+B-F*G)^2 ≤ G^2*V) : B < 2*A := by
  apply Nat.lt_of_not_ge
  intro bad
  have vb := varianceBound F G M A B V hM ratio refined upper bad
  have cm := closeM F G M A B hF hM hMF ratio moment upper bad
  have cap := capUpper F G (A+B) V hF hG vb cov
  have cap40 := Nat.mul_le_mul_left 40 cap
  have r := Nat.mul_le_mul_left (29*F) ratio
  have upperD : 1000*(A+B) ≤ 1189*F^2 := by grind
  have big := monotone (40*F) (31*F) (40*M) cm (Nat.mul_le_mul_left _ hMF)
  have d1 : 40*F-31*F=9*F := by omega
  have d2 : 40*F-40*M=40*(F-M) := by omega
  rw [d1,d2] at big
  have mo := Nat.mul_le_mul_left 64000 moment
  have low : 101711*F^3 ≤ 256000*F*A := by grind
  have lowA : 101711*F^2 ≤ 256000*A := by
    have e : F*(101711*F^2) ≤ F*(256000*A) := by grind
    exact Nat.le_of_mul_le_mul_left e hF
  have low3 := Nat.mul_le_mul_left 3 lowA
  have ba := Nat.mul_le_mul_left 256000 bad
  have lowerD : 305133*F^2 ≤ 256000*(A+B) := by grind
  have lower1000 := Nat.mul_le_mul_left 1000 lowerD
  have upper256000 := Nat.mul_le_mul_left 256000 upperD
  have impossible : 305133000*F^2 ≤ 304384000*F^2 := by grind
  exact (by decide : ¬ (305133000 ≤ 304384000)) (Nat.le_of_mul_le_mul_right impossible (Nat.pow_pos hF))

structure Row where
  h : Nat
  c : Nat
  m : Nat
  a : Nat

def Valid (r : Row) : Prop := 0 < r.h ∧ r.c*r.m ≤ r.h*r.a

def Ordered (r s : Row) : Prop :=
  s.h*r.c ≥ r.h*s.c ∧ s.h*r.m ≥ r.h*s.m

theorem rearrange (x y u v : Nat) (hxy : y ≤ x) (huv : v ≤ u) :
    x*v+y*u ≤ x*u+y*v := by
  have ex : x=y+(x-y) := by omega
  have eu : u=v+(u-v) := by omega
  have E : x*u+y*v = x*v+y*u+(x-y)*(u-v) := by grind
  omega

theorem pair (r s : Row) (hr : Valid r) (hs : Valid s) (ho : Ordered r s) :
    r.c*s.m+s.c*r.m ≤ r.h*s.a+s.h*r.a := by
  have h0 := rearrange (s.h*r.c) (r.h*s.c) (s.h*r.m) (r.h*s.m) ho.1 ho.2
  have l1 := Nat.mul_le_mul_left (s.h^2) hr.2
  have l2 := Nat.mul_le_mul_left (r.h^2) hs.2
  have all : (r.h*s.h)*(r.c*s.m+s.c*r.m) ≤
      (r.h*s.h)*(r.h*s.a+s.h*r.a) := by grind
  exact Nat.le_of_mul_le_mul_left all (Nat.mul_pos hr.1 hs.1)

def sumH (xs : List Row) := (xs.map Row.h).sum
def sumC (xs : List Row) := (xs.map Row.c).sum
def sumM (xs : List Row) := (xs.map Row.m).sum
def sumA (xs : List Row) := (xs.map Row.a).sum

theorem crossSum (r : Row) (xs : List Row)
    (h : ∀ s ∈ xs, r.c*s.m+s.c*r.m ≤ r.h*s.a+s.h*r.a) :
    r.c*sumM xs+sumC xs*r.m ≤ r.h*sumA xs+sumH xs*r.a := by
  induction xs with
  | nil => simp [sumH,sumC,sumM,sumA]
  | cons s xs ih =>
    have hs := h s (by simp)
    have ht := ih (fun t ht => h t (by simp [ht]))
    simp only [sumH,sumC,sumM,sumA,List.map_cons,List.sum_cons] at *
    grind

theorem weightedChebyshev (xs : List Row)
    (hv : ∀ r ∈ xs, Valid r) (ho : xs.Pairwise Ordered) :
    sumC xs * sumM xs ≤ sumH xs * sumA xs := by
  induction xs with
  | nil => simp [sumH,sumC,sumM,sumA]
  | cons r xs ih =>
    have hr := hv r (by simp)
    have hvt : ∀ s ∈ xs, Valid s := fun s hs => hv s (by simp [hs])
    have ho' := List.pairwise_cons.mp ho
    have ht := ih hvt ho'.2
    have hcross := crossSum r xs (fun s hs => pair r s hr (hvt s hs) (ho'.1 s hs))
    have hdiag := hr.2
    simp only [sumH,sumC,sumM,sumA,List.map_cons,List.sum_cons] at *
    grind


theorem cloneCriterion (K n f g C h A B : Nat)
    (hC : 0 < C) (upper : K*B ≤ n*g*C)
    (refined : C*h ≤ 2*A*f)
    (criterion : n*f*g < K*h) : B < 2*A := by
  have u := Nat.mul_le_mul_right f upper
  have v := Nat.mul_lt_mul_of_pos_right criterion hC
  have w := Nat.mul_le_mul_left K refined
  have t : (K*f)*B < (K*f)*(2*A) := by grind
  exact Nat.lt_of_mul_lt_mul_left t

end VarianceFacet
#print axioms VarianceFacet.nearTie
#print axioms VarianceFacet.weightedChebyshev
#print axioms VarianceFacet.cloneCriterion
