import SlitGeometry
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Tactic.Abel

namespace OrderTwoSlit
open OrderTwoRecover
variable {F : Type*} [AddCommGroup F]
variable (T : F ≃+ F)

def cub (x : F) := T (T (T x))
def dev (x : F) := cub T x - x

def fixed : AddSubgroup F where
  carrier := {x | cub T x = x}
  zero_mem' := by simp [cub]
  add_mem' := by
    intro x y hx hy
    change cub T x = x at hx
    change cub T y = y at hy
    change cub T (x+y) = x+y
    simpa only [cub, map_add] using congrArg₂ (· + ·) hx hy
  neg_mem' := by
    intro x hx
    change cub T x = x at hx
    change cub T (-x) = -x
    simpa only [cub, map_neg] using congrArg Neg.neg hx

def restrictT : fixed T ≃+ fixed T where
  toFun x := ⟨T x, congrArg T x.property⟩
  invFun x := ⟨T.symm x, by
    change cub T (T.symm x) = T.symm x
    apply T.injective
    have hx : cub T (x : F) = (x : F) := x.property
    simpa only [cub,T.apply_symm_apply] using hx⟩
  left_inv x := Subtype.ext (T.symm_apply_apply x)
  right_inv x := Subtype.ext (T.apply_symm_apply x)
  map_add' x y := Subtype.ext (map_add T (x : F) (y : F))

theorem cube_restrict (x : fixed T) :
    cub (restrictT T) x = x := Subtype.ext x.property

def affine (a : F) : Rev F where
  run x := T x + a
  rev x := T.symm (x-a)
  left x := by simp
  right x := by simp

def rebase (o a : F) := T o + a - o

theorem fixed_rebase {a b : F} (hd : cub T (b-a) = b-a)
    {s : F} (hs : dev T a = T (dev T s) - dev T s) :
    rebase T (-s) a ∈ fixed T ∧ rebase T (-s) b ∈ fixed T := by
  have hdiff : cub T b - cub T a = b-a := by simpa only [cub, map_sub] using hd
  have hz : cub T (T (-s)) = T (cub T (-s)) := rfl
  simp only [dev, map_sub] at hs
  constructor
  · change cub T (rebase T (-s) a) = rebase T (-s) a
    simp only [rebase,cub,map_add,map_sub,map_neg] at *
    rw [show T (T (T a)) = a + (T (T (T (T s))) - T s - (T (T (T s)) - s)) by
        rw [← hs]; abel]
    abel
  · change cub T (rebase T (-s) b) = rebase T (-s) b
    simp only [rebase,cub,map_add,map_sub,map_neg] at *
    rw [show T (T (T b)) = b + (T (T (T a)) - a) by calc
        _ = (T (T (T b)) - T (T (T a))) + T (T (T a)) := by abel
        _ = _ := by rw [hdiff]; abel, hs]
    abel

theorem lift_fixed_cycle {o a b : F}
    (ha : rebase T o a ∈ fixed T) (hb : rebase T o b ∈ fixed T)
    {n : Nat}
    (h : HasCycle (affine (restrictT T) ⟨rebase T o a,ha⟩)
      (affine (restrictT T) ⟨rebase T o b,hb⟩) n) :
    HasCycle (affine T a) (affine T b) n := by
  let f : Node (fixed T) → Node F := fun p => (p.1,p.2.1,p.2.2.val + o)
  have hf : ∀ {p q}, f p = f q → p=q := by
    intro ⟨s,r,x⟩ ⟨s',r',y⟩ e
    simp only [f, Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,ex⟩ := e
    cases Subtype.ext (add_right_cancel ex)
    rfl
  apply cycle_map f hf _ h
  intro p q e
  induction e with
  | idEdge r x => exact .idEdge r (x.val+o)
  | cross0 x => exact .cross0 (x.val+o)
  | marked0 x =>
    have eq : T x.val + rebase T o a + o = T (x.val + o) + a := by
      simp only [rebase,map_add]; abel
    change Edge _ _ (L false (x.val+o)) (R false (T x.val + rebase T o a + o))
    rw [eq]
    exact .marked0 (x.val+o)
  | marked1 x =>
    have eq : T x.val + rebase T o b + o = T (x.val + o) + b := by
      simp only [rebase,map_add]; abel
    change Edge _ _ (L true (x.val+o)) (R true (T x.val + rebase T o b + o))
    rw [eq]
    exact .marked1 (x.val+o)
  | inv _ ih => exact .inv ih

theorem fixed_halving (half : Function.Bijective (fun x : F => x+x)) :
    Function.Bijective (fun x : fixed T => x+x) := by
  constructor
  · intro x y h
    apply Subtype.ext
    exact half.1 (congrArg Subtype.val h)
  · intro x
    obtain ⟨z,hz⟩ := half.2 (x : F)
    have hfix : cub T z = z := by
      apply half.1
      calc
        cub T z + cub T z = cub T (z+z) := by simp only [cub,map_add]
        _ = cub T (x : F) := congrArg (cub T) hz
        _ = (x : F) := x.property
        _ = z+z := hz.symm
    exact ⟨⟨z,hfix⟩,Subtype.ext hz⟩

theorem restrict_origin_cycle {a b s : F}
    (half : Function.Bijective (fun x : F => x+x))
    (hd : cub T (b-a) = b-a)
    (hs : dev T a = T (dev T s) - dev T s)
    (ha : ∀ x, T x - x ≠ a) (hb : ∀ x, T x - x ≠ b)
    (hne : T (b-a) ≠ b-a)
    (cubic_case : ∀ a' b' : fixed T,
      Function.Bijective (fun x : fixed T => x+x) →
      (∀ x : fixed T, cub (restrictT T) x = x) →
      (∀ x : fixed T, restrictT T x - x ≠ a') →
      (∀ x : fixed T, restrictT T x - x ≠ b') →
      restrictT T (b'-a') ≠ b'-a' →
      ∃ n, (n=4 ∨ n=8 ∨ n=16 ∨ n=32) ∧
        HasCycle (affine (restrictT T) a') (affine (restrictT T) b') n) :
    ∃ n, (n=4 ∨ n=8 ∨ n=16 ∨ n=32) ∧ HasCycle (affine T a) (affine T b) n := by
  obtain ⟨ma,mb⟩ := fixed_rebase T hd hs
  let o := -s
  let a' : fixed T := ⟨rebase T o a,ma⟩
  let b' : fixed T := ⟨rebase T o b,mb⟩
  have nonImage (c : F) (hc : ∀ x, T x-x ≠ c)
      (mc : rebase T o c ∈ fixed T) :
      ∀ x : fixed T, restrictT T x - x ≠ (⟨rebase T o c,mc⟩ : fixed T) := by
    intro x hx
    have hv : T (x : F) - x = rebase T o c := congrArg Subtype.val hx
    apply hc ((x : F)-o)
    simp only [map_sub, rebase] at *
    calc
      _ = (T (x : F) - x) - T o + o := by abel
      _ = _ := by rw [hv]; abel
  have hne' : restrictT T (b'-a') ≠ b'-a' := by
    intro e
    have ev : T (rebase T o b - rebase T o a) = rebase T o b - rebase T o a :=
      congrArg Subtype.val e
    have hsub : rebase T o b - rebase T o a = b-a := by simp only [rebase]; abel
    exact hne (hsub ▸ ev)
  obtain ⟨n,hn,h⟩ := cubic_case a' b' (fixed_halving T half) (cube_restrict T)
    (nonImage a ha ma) (nonImage b hb mb) hne'
  exact ⟨n,hn,lift_fixed_cycle T ma mb h⟩

#print axioms fixed_rebase
#print axioms cube_restrict
#print axioms lift_fixed_cycle
#print axioms fixed_halving
#print axioms restrict_origin_cycle
end OrderTwoSlit
