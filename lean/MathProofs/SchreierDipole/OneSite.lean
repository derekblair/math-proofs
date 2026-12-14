import MathProofs.SchreierDipole.Orbit
import MathProofs.SchreierDipole.Markings
import MathProofs.SchreierDipole.Odd

/-! On a single outer site a common translation quotient of the two marks
would factor through the abelianization, killing the entire fiber. -/
namespace SchreierDipole.One
open Affine
open scoped IsMulCommutative

variable {G : Type*} [Group G] (H : Subgroup G) (x y : G)
  [IsMulCommutative (commutator G)]

def home : Fiber H → Coset H := sheet H x y 0

theorem home_coord (a : commutator G) : home H x y (coord H a) = coset H a := by
  simp [home,rep]

theorem home_inj : Function.Injective (home H x y) := by
  intro s t
  obtain ⟨a,rfl⟩ := coord_surj H s
  obtain ⟨b,rfl⟩ := coord_surj H t
  rw [home_coord,home_coord,coset_eq,coord_eq]
  exact id

theorem home_onto (gen : Subgroup.closure ({x,y} : Set G) = ⊤)
    (hx : Abelianization.of x ∈ stabilizerImage H) (hy : Abelianization.of y ∈ stabilizerImage H) :
    Function.Surjective (home H x y) := by
  have all : ⊤ ≤ (stabilizerImage H).comap Abelianization.of := by
    rw [← gen]
    apply (Subgroup.closure_le _).mpr
    intro z hz
    rcases (show z = x ∨ z = y by simpa using hz) with rfl|rfl
    · exact hx
    · exact hy
  intro a
  refine Quotient.inductionOn a ?_
  intro g
  obtain ⟨h,hh,he⟩ := (show Abelianization.of g ∈ stabilizerImage H from all (Subgroup.mem_top g))
  let t : commutator G := ⟨h⁻¹*g,by
    rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]⟩
  refine ⟨coord H t,?_⟩
  change home H x y _ = coset H g
  rw [home_coord,coset_eq]
  simpa [t] using hh

theorem commutes (h k : H) (u : Fiber H) :
    linear H h (linear H k u) = linear H k (linear H h u) := by
  obtain ⟨a,rfl⟩ := coord_surj H u
  change coord H (Affine.conj H h (Affine.conj H k a)) =
    coord H (Affine.conj H k (Affine.conj H h a))
  let c : commutator G := ⟨(k : G)*h*((h : G)*k)⁻¹,by
    rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_mul,mul_comm
      (Abelianization.of (k : G)),mul_inv_cancel]⟩
  have e := congrArg (fun b : commutator G => (b : G)) (mul_comm c a)
  change (k : G)*h*((h : G)*k)⁻¹*a = (a : G)*((k : G)*h*((h : G)*k)⁻¹) at e
  congr 1
  apply Subtype.ext
  simp only [Affine.conj]
  calc
    _ = ((k : G)*h)⁻¹ * (a * ((k : G)*h*((h : G)*k)⁻¹)) * ((h : G)*k) := by group
    _ = _ := by rw [← e]; group

theorem wrap_home (h : H) (z : G) (e : Abelianization.of (h : G) = Abelianization.of z) :
    ∃ a, ∀ t, move H z (home H x y t) = home H x y (linear H h t + a) := by
  obtain ⟨a,ha⟩ := wrap H x z h (p := 0) (q := 0) (by simpa [marked] using e)
  have same (b : Fiber H) : home H x y b = sheet H x z 0 b := by
    obtain ⟨c,rfl⟩ := coord_surj H b
    simp [home,rep]
  exact ⟨a,fun t => by rw [same,same,ha]⟩

omit [IsMulCommutative (commutator G)] in
theorem additive {Q : Type*} [AddCommGroup Q] (f : G → Q)
    (gen : Subgroup.closure ({x,y} : Set G) = ⊤) (one : f 1 = 0)
    (hx : ∀ t, f (t*x) = f t + f x) (hy : ∀ t, f (t*y) = f t + f y)
    (a : commutator G) : f a = 0 := by
  have law (g : G) : ∀ t, f (t*g) = f t + f g := by
    have mem : g ∈ Subgroup.closure ({x,y} : Set G) := by rw [gen]; exact Subgroup.mem_top _
    induction mem using Subgroup.closure_induction with
    | mem g hg =>
      rcases (show g = x ∨ g = y by simpa using hg) with rfl|rfl
      · exact hx
      · exact hy
    | one => simp [one]
    | mul g h _ _ hg hh =>
      intro t
      rw [← mul_assoc,hh,hg,hh,add_assoc]
    | inv g _ hg =>
      intro t
      apply add_right_cancel (b := f g)
      rw [← hg,add_assoc,← hg,inv_mul_cancel_right,inv_mul_cancel,one,add_zero]
  let φ : G →* Multiplicative Q :=
    ⟨⟨fun t => Multiplicative.ofAdd (f t),congrArg Multiplicative.ofAdd one⟩,
      fun t g => congrArg Multiplicative.ofAdd (law g t)⟩
  have he : φ a = 1 := by rw [← Abelianization.lift_apply_of,of_derived,map_one]
  exact congrArg Multiplicative.toAdd he

theorem span (gen : Subgroup.closure ({x,y} : Set G) = ⊤)
    (sur : Function.Surjective (home H x y)) (X Y : AddAut (Fiber H)) (a b : Fiber H)
    (hx : ∀ t, move H x (home H x y t) = home H x y (X t + a))
    (hy : ∀ t, move H y (home H x y t) = home H x y (Y t + b))
    (t : Fiber H) : ∃ r s, delta X r + delta Y s = t := by
  let D := (delta X).range ⊔ (delta Y).range
  let q : Fiber H →+ (Fiber H ⧸ D) := QuotientAddGroup.mk' _
  let e := Equiv.ofBijective _ (show Function.Bijective (home H x y) from ⟨home_inj _ _ _,sur⟩)
  let f (g : G) := q (e.symm (coset H g))
  have fe (c : commutator G) : f c = q (coord H c) := by
    change q (e.symm _) = _
    rw [← home_coord H x y c]
    exact congrArg q (e.symm_apply_apply (coord H c))
  have one : f 1 = 0 := (fe 1).trans (map_zero q)
  have law (z : G) (T : AddAut (Fiber H)) (v : Fiber H) (inc : (delta T).range ≤ D)
      (h : ∀ t, move H z (home H x y t) = home H x y (T t + v)) (g : G) :
      f (g*z) = f g + f z := by
    have step (u : G) : f (u*z) = f u + q v := by
      let s := e.symm (coset H u)
      have hq : q (T s) = q s := by
        rw [← sub_eq_zero,← map_sub q (T s) s]
        exact (QuotientAddGroup.eq_zero_iff _).mpr (inc (AddMonoidHom.mem_range.mpr ⟨s,rfl⟩))
      have eq : coset H (u*z) = e (T s + v) := by
        rw [← move_coset,← show home H x y s = coset H u from e.apply_symm_apply _]
        exact h s
      change q (e.symm _) = q s + q v
      rw [eq,e.symm_apply_apply,map_add,hq]
    have he := step 1
    rw [one_mul,one] at he
    have he' : f z = q v := he.trans (zero_add (q v))
    rw [step,he']
  obtain ⟨c,rfl⟩ := coord_surj H t
  have eq := additive x y f gen one (law x X a le_sup_left hx) (law y Y b le_sup_right hy) c
  rw [fe] at eq
  have mem : coord H c ∈ D := (QuotientAddGroup.eq_zero_iff _).mp eq
  obtain ⟨r,hr,s,hs,h⟩ := AddSubgroup.mem_sup.mp mem
  obtain ⟨u,rfl⟩ := AddMonoidHom.mem_range.mp hr
  obtain ⟨v,rfl⟩ := AddMonoidHom.mem_range.mp hs
  exact ⟨u,v,h⟩

end SchreierDipole.One
