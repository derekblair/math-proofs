import SharpKLWeightedMesh

namespace SharpKL
open Real Set

private def unitClamp (x : ℝ) : ℝ := max 0 (min x 1)

private theorem unitClamp_mem (x : ℝ) : unitClamp x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

private theorem unitClamp_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : unitClamp x=x := by
  unfold unitClamp
  rw [min_eq_left hx.2,max_eq_right hx.1]

private theorem unitClamp_mono : Monotone unitClamp := by
  intro x y h
  exact max_le_max le_rfl (min_le_min h le_rfl)

private theorem unimodal_product_increment {g h G : ℝ → ℝ} {x y H C : ℝ}
    (hgy : 0≤h y) (hH : h y≤H) (hC : g x≤C) (hh : h x≤h y)
    (hG : G x≤G y) (hInc : g y-g x≤G y-G x) :
    g y*h y-g x*h x≤(H*G y+C*h y)-(H*G x+C*h x) := by
  have hA := (mul_le_mul_of_nonneg_right hInc hgy).trans
    (mul_le_mul_of_nonneg_left hH (sub_nonneg.mpr hG))
  have hB := mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr hh)
  linarith only [hA,hB]

/-- Explicit monotone early and late increment allowances for a unimodal
nonnegative kernel times an increasing weight. Their budgets are local on
the early segment, global on the late segment, and no BV theory is needed. -/
theorem unimodal_product_mesh_envelopes {g h : ℝ → ℝ} {c Y C₀ C₁ : ℝ}
    (hc : c ∈ Icc (0:ℝ) 1) (hY : Y ∈ Icc (0:ℝ) 1)
    (hUp : MonotoneOn g (Icc 0 c)) (hDn : AntitoneOn g (Icc c 1))
    (hMono : MonotoneOn h (Icc 0 1)) (hOne : 1≤h 0)
    (hg : ∀ x ∈ Icc (0:ℝ) 1, 0≤g x)
    (hC₀ : ∀ x ∈ Icc (0:ℝ) Y, g x≤C₀)
    (hC₁ : ∀ x ∈ Icc (0:ℝ) 1, g x≤C₁) :
    ∃ V W : ℝ → ℝ, Monotone V ∧ Monotone W ∧ (∀ x≤Y, W x=W Y) ∧
      (∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x≤y →
        g y*h y-g x*h x≤(V y-V x)+(W y-W x)) ∧
      V 1-V 0≤(2*h Y-1)*C₀ ∧ W 1-W 0≤(2*h 1-1)*C₁ := by
  let G : ℝ → ℝ := fun x => g (min c (unitClamp x))
  let H : ℝ → ℝ := fun x => h (unitClamp x)
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,by norm_num⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num,le_rfl⟩
  have hMin (x : ℝ) : min c (unitClamp x) ∈ Icc (0:ℝ) c :=
    ⟨le_min hc.1 (unitClamp_mem x).1,min_le_left _ _⟩
  have hHmono : Monotone H := fun _ _ hxy =>
    hMono (unitClamp_mem _) (unitClamp_mem _) (unitClamp_mono hxy)
  have hGmono : Monotone G := fun _ _ hxy =>
    hUp (hMin _) (hMin _) (min_le_min le_rfl (unitClamp_mono hxy))
  have hHeq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : H x=h x := by
    unfold H
    rw [unitClamp_eq hx]
  have hGeq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : G x=g (min c x) := by
    unfold G
    rw [unitClamp_eq hx]
  have hGInc {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x≤y) :
      g y-g x≤G y-G x := by
    rw [hGeq hx,hGeq hy]
    by_cases hyc : y≤c
    · rw [min_eq_right hyc,min_eq_right (hxy.trans hyc)]
    · have hcy := le_of_not_ge hyc
      rw [min_eq_left hcy]
      by_cases hcx : c≤x
      · rw [min_eq_left hcx,sub_self]
        exact sub_nonpos.mpr (hDn ⟨hcx,hx.2⟩ ⟨hcy,hy.2⟩ hxy)
      · rw [min_eq_right (le_of_not_ge hcx)]
        exact sub_le_sub_right (hDn ⟨le_rfl,hc.2⟩ ⟨hcy,hy.2⟩ hcy) _
  have hPos {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 1≤h x :=
    hOne.trans (hMono h0 hx hx.1)
  have hCY : 0≤C₀ := (hg 0 h0).trans (hC₀ 0 ⟨le_rfl,hY.1⟩)
  have hC1 : 0≤C₁ := (hg 0 h0).trans (hC₁ 0 h0)
  have hYp : 0≤h Y := by linarith only [hPos hY]
  have h1p : 0≤h 1 := by linarith only [hPos h1]
  let V : ℝ → ℝ := fun x => h Y*G (min x Y)+C₀*H (min x Y)
  let W : ℝ → ℝ := fun x => h 1*G (max x Y)+C₁*H (max x Y)
  have hV : Monotone V := fun _ _ hxy => add_le_add
    (mul_le_mul_of_nonneg_left (hGmono (min_le_min hxy le_rfl)) hYp)
    (mul_le_mul_of_nonneg_left (hHmono (min_le_min hxy le_rfl)) hCY)
  have hW : Monotone W := fun _ _ hxy => add_le_add
    (mul_le_mul_of_nonneg_left (hGmono (max_le_max hxy le_rfl)) h1p)
    (mul_le_mul_of_nonneg_left (hHmono (max_le_max hxy le_rfl)) hC1)
  have hFlat (x : ℝ) (hx : x≤Y) : W x=W Y := by dsimp [W]; rw [max_eq_right hx,max_self]
  have early {x y : ℝ} (hx : x ∈ Icc (0:ℝ) Y) (hy : y ∈ Icc (0:ℝ) Y) (hxy : x≤y) :
      g y*h y-g x*h x≤V y-V x := by
    have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans hY.2⟩
    have hy1 : y ∈ Icc (0:ℝ) 1 := ⟨hy.1,hy.2.trans hY.2⟩
    dsimp [V]
    rw [min_eq_left hx.2,min_eq_left hy.2,hHeq hx1,hHeq hy1]
    exact unimodal_product_increment (by linarith only [hPos hy1])
      (hMono hy1 hY hy.2) (hC₀ x hx) (hMono hx1 hy1 hxy) (hGmono hxy) (hGInc hx1 hy1 hxy)
  have late {x y : ℝ} (hx : x ∈ Icc Y (1:ℝ)) (hy : y ∈ Icc Y (1:ℝ)) (hxy : x≤y) :
      g y*h y-g x*h x≤W y-W x := by
    have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨hY.1.trans hx.1,hx.2⟩
    have hy1 : y ∈ Icc (0:ℝ) 1 := ⟨hY.1.trans hy.1,hy.2⟩
    dsimp [W]
    rw [max_eq_left hx.1,max_eq_left hy.1,hHeq hx1,hHeq hy1]
    exact unimodal_product_increment (by linarith only [hPos hy1])
      (hMono hy1 h1 hy.2) (hC₁ x hx1) (hMono hx1 hy1 hxy) (hGmono hxy) (hGInc hx1 hy1 hxy)
  refine ⟨V,W,hV,hW,hFlat,?_,?_,?_⟩
  · intro x hx y hy hxy
    rcases le_total y Y with hyY|hYy
    · have hE := early ⟨hx.1,hxy.trans hyY⟩ ⟨hy.1,hyY⟩ hxy
      linarith only [hE,hW hxy]
    rcases le_total x Y with hxY|hYx
    · have hE := early ⟨hx.1,hxY⟩ ⟨hY.1,le_rfl⟩ hxY
      have hL := late ⟨le_rfl,hY.2⟩ ⟨hYy,hy.2⟩ hYy
      have hvY := hV hYy
      have hwY := hW hxY
      linarith only [hE,hL,hvY,hwY]
    · have hL := late ⟨hYx,hx.2⟩ ⟨hYy,hy.2⟩ hxy
      linarith only [hL,hV hxy]
  · have hG0 : 0≤G 0 := hg _ ⟨(hMin 0).1,(hMin 0).2.trans hc.2⟩
    have hGY : G Y≤C₀ := by
      rw [hGeq hY]
      exact hC₀ _ ⟨le_min hc.1 hY.1,min_le_right _ _⟩
    have hgb := mul_le_mul_of_nonneg_left (show G Y-G 0≤C₀ by linarith only [hGY,hG0]) hYp
    have hhb := mul_le_mul_of_nonneg_left (show h Y-h 0≤h Y-1 by linarith only [hOne]) hCY
    dsimp [V]
    rw [min_eq_right hY.2,min_eq_left hY.1,hHeq hY,hHeq h0]
    linarith only [hgb,hhb]
  · have hGY : 0≤G Y := hg _ ⟨(hMin Y).1,(hMin Y).2.trans hc.2⟩
    have hG1 : G 1≤C₁ := hC₁ _ ⟨(hMin 1).1,(hMin 1).2.trans hc.2⟩
    have hgb := mul_le_mul_of_nonneg_left (show G 1-G Y≤C₁ by linarith only [hG1,hGY]) h1p
    have hhb := mul_le_mul_of_nonneg_left (show h 1-h Y≤h 1-1 by linarith only [hPos hY]) hC1
    dsimp [W]
    rw [max_eq_left hY.2,max_eq_right hY.1,hHeq h1,hHeq hY]
    linarith only [hgb,hhb]

#print axioms unimodal_product_mesh_envelopes
end SharpKL
