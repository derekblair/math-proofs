import ParityBridge
import Mathlib.Data.ZMod.Basic

namespace MarkedTreeCut.FivePalette

open scoped BigOperators
abbrev Bit := ZMod 2
abbrev Color := Bit×Bit

def sA : Color := (0,1)
def sB : Color := (1,0)
def sC : Color := (1,1)

def Lmap : Color →+ Color where
  toFun c := (c.2,c.1)
  map_zero' := rfl
  map_add' _ _ := rfl

def Rmap : Color →+ Color where
  toFun c := (c.1+c.2,c.2)
  map_zero' := rfl
  map_add' a b := by ext <;> simp <;> ac_rfl

def swapMap : Color →+ Color where
  toFun c := (c.1,c.2+c.1)
  map_zero' := rfl
  map_add' a b := by ext <;> simp <;> ac_rfl

theorem l2 : ∀ c : Color, Lmap (Lmap c)=c := by decide
theorem r2 : ∀ c : Color, Rmap (Rmap c)=c := by decide
theorem t2 : ∀ c : Color, swapMap (swapMap c)=c := by decide

theorem nzPair : ∀ u v : Color, u≠0 → v≠0 → u+v=sA →
    (u=sB ∧ v=sC) ∨ (u=sC ∧ v=sB) := by decide

theorem map_flow {M C D : Type*} [DecidableEq M] [AddCommGroup C] [AddCommGroup D]
    (φ : C →+ D) (hinj : Function.Injective φ)
    {b : Branch M} {a : C} {f : M→C} (h : Flow b a f) :
    Flow b (φ a) (fun i => φ (f i)) := by
  induction h with
  | @leaf m c hn =>
    have ha : φ c ≠ 0 := fun hu => hn (hinj (hu.trans φ.map_zero.symm))
    have hm : (fun i => φ (pointFlux m c i))=pointFlux m (φ c) := by
      funext i
      by_cases hi : i=m <;> simp [pointFlux,hi]
    rw [hm]
    exact .leaf m ha
  | fork h1 h2 hn ih1 ih2 =>
    have hne : φ (_+_) ≠ 0 := fun hu => hn (hinj (hu.trans φ.map_zero.symm))
    rw [map_add] at hne ⊢
    have hh := Flow.fork ih1 ih2 hne
    simpa only [Pi.add_apply,map_add] using hh

def projection (f : Fin 5→Color) : Fin 4→Color :=
  fun i => f i.castSucc

def profile (b : Branch (Fin 5)) : Set (Fin 4→Color) :=
  {p | ∃ f : Fin 5→Color, Flow b sA f ∧ projection f=p}

def map4 (f : Color→+Color) (p : Fin 4→Color) := fun i => f (p i)

theorem projected_leaf (m : Fin 5) :
    profile (.leaf m)={projection (pointFlux m sA)} := by
  ext p
  constructor
  · rintro ⟨f,h,rfl⟩
    have d := dp_complete h
    exact d.2 ▸ rfl
  · intro h
    have hh : p=projection (pointFlux m sA) := h
    subst p
    exact ⟨_,Flow.leaf m (by decide),rfl⟩

theorem l_inj : Function.Injective Lmap := Function.LeftInverse.injective l2
theorem r_inj : Function.Injective Rmap := Function.LeftInverse.injective r2
theorem t_inj : Function.Injective swapMap := Function.LeftInverse.injective t2

private theorem LBA : Lmap sB=sA := by decide
private theorem RCA : Rmap sC=sA := by decide
private theorem LAB : Lmap sA=sB := by decide
private theorem RAC : Rmap sA=sC := by decide
private theorem TAB : swapMap sA=sA := by decide
private theorem TCB : swapMap sC=sB := by decide
private theorem TBC : swapMap sB=sC := by decide
private theorem plusBC : sB+sC=sA := by decide

theorem normalized_fork (x y : Branch (Fin 5)) (p : Fin 4→Color) :
    p∈profile (.fork x y) ↔
      ∃ a ∈ profile x, ∃ b ∈ profile y,
        p=map4 Lmap a+map4 Rmap b ∨
        p=map4 swapMap (map4 Lmap a+map4 Rmap b) := by
  constructor
  · rintro ⟨f,h,hp⟩
    have hh := dp_complete h
    obtain ⟨_,u,v,g,k,hs,hf,hx,hy⟩ := hh
    have gx := color_nonzero (dp_sound hx)
    have gy := color_nonzero (dp_sound hy)
    have hh : projection (g+k)=p := hf ▸ hp
    rcases nzPair u v gx gy hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · let a := fun i => Lmap (g i)
      let b := fun i => Rmap (k i)
      have ha := map_flow Lmap l_inj (dp_sound hx)
      have hb := map_flow Rmap r_inj (dp_sound hy)
      rw [LBA] at ha
      rw [RCA] at hb
      refine ⟨projection a,⟨a,ha,rfl⟩,projection b,⟨b,hb,rfl⟩,Or.inl ?_⟩
      rw [←hh]
      funext i
      change g i.castSucc+k i.castSucc =
        Lmap (Lmap (g i.castSucc))+Rmap (Rmap (k i.castSucc))
      rw [l2,r2]
    · let a := fun i => Lmap (swapMap (g i))
      let b := fun i => Rmap (swapMap (k i))
      have ha := map_flow Lmap l_inj (map_flow swapMap t_inj (dp_sound hx))
      have hb := map_flow Rmap r_inj (map_flow swapMap t_inj (dp_sound hy))
      rw [TCB,LBA] at ha
      rw [TBC,RCA] at hb
      refine ⟨projection a,⟨a,ha,rfl⟩,projection b,⟨b,hb,rfl⟩,Or.inr ?_⟩
      rw [←hh]
      funext i
      change g i.castSucc+k i.castSucc =
        swapMap (Lmap (Lmap (swapMap (g i.castSucc)))+
          Rmap (Rmap (swapMap (k i.castSucc))))
      rw [l2,r2,map_add,t2,t2]
  · rintro ⟨a,⟨f,hf,rfl⟩,b,⟨g,hg,rfl⟩,h⟩
    have hx := map_flow Lmap l_inj hf
    have hy := map_flow Rmap r_inj hg
    rw [LAB] at hx
    rw [RAC] at hy
    have bcnz : sB+sC≠0 := by decide
    have base := Flow.fork hx hy bcnz
    rw [plusBC] at base
    rcases h with rfl|rfl
    · exact ⟨_,base,rfl⟩
    · have swapped := map_flow swapMap t_inj base
      rw [TAB] at swapped
      exact ⟨_,swapped,rfl⟩

theorem projection_inj_on_stem {f g : Fin 5→Color}
    (hf : (∑ i,f i)=sA) (hg : (∑ i,g i)=sA)
    (eq : projection f=projection g) : f=g := by
  have h : prescribedFluxEquiv 4 sA ⟨f,hf⟩ = prescribedFluxEquiv 4 sA ⟨g,hg⟩ := eq
  exact congrArg Subtype.val ((prescribedFluxEquiv 4 sA).injective h)

theorem zero_join_iff_profile_intersection (x y : Branch (Fin 5)) :
    ProfileFits x y sA 0 ↔ ∃ p, p∈profile x ∧ p∈profile y := by
  rw [zero_glue_iff_common (show ∀ a : Color, a+a=0 by decide)]
  constructor
  · rintro ⟨f,hx,hy⟩
    exact ⟨_,⟨f,dp_sound hx,rfl⟩,⟨f,dp_sound hy,rfl⟩⟩
  · rintro ⟨p,⟨f,hf,ef⟩,⟨g,hg,eg⟩⟩
    have eq := projection_inj_on_stem (flux_sum_eq_stem hf) (flux_sum_eq_stem hg)
      (ef.trans eg.symm)
    subst g
    exact ⟨f,dp_complete hf,dp_complete hg⟩

#print axioms normalized_fork
#print axioms zero_join_iff_profile_intersection
end MarkedTreeCut.FivePalette
