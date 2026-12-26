import Mathlib
namespace UniformDRC
noncomputable section

def p2 (t : ℝ) : ℝ := 2*t/(1+t^2)
def p5 (t : ℝ) : ℝ := (5*t+10*t^3+t^5)/(1+10*t^2+5*t^4)
def inRange (l x u : ℝ) : Prop := l≤x ∧ x≤u

theorem pow_range (n : ℕ) (l x u l' u' : ℝ) (hl : 0≤l)
    (h : inRange l x u) (hlo : l'≤l^n) (hhi : u^n≤u') :
    inRange l' (x^n) u' := by
  exact ⟨hlo.trans (pow_le_pow_left₀ hl h.1 n),
    (pow_le_pow_left₀ (hl.trans h.1) h.2 n).trans hhi⟩

theorem p2_range (l x u l' u' : ℝ) (hl : 0≤l) (h : inRange l x u)
    (hlo : l'≤2*l/(1+u^2)) (hhi : 2*u/(1+l^2)≤u') :
    inRange l' (p2 x) u' := by
  have h_l := h.1
  have h_u := h.2
  have hx : 0≤x := hl.trans h.1
  have hu : 0≤u := hx.trans h.2
  have h2l := pow_le_pow_left₀ hl h.1 2
  have h2u := pow_le_pow_left₀ hx h.2 2
  unfold p2
  exact ⟨hlo.trans (div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)),
    (div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)).trans hhi⟩

theorem p5_range (l x u l' u' : ℝ) (hl : 0≤l) (h : inRange l x u)
    (hlo : l'≤(5*l+10*l^3+l^5)/(1+10*u^2+5*u^4))
    (hhi : (5*u+10*u^3+u^5)/(1+10*l^2+5*l^4)≤u') :
    inRange l' (p5 x) u' := by
  have h_l := h.1
  have h_u := h.2
  have hx : 0≤x := hl.trans h.1
  have hu : 0≤u := hx.trans h.2
  have h2l := pow_le_pow_left₀ hl h.1 2
  have h2u := pow_le_pow_left₀ hx h.2 2
  have h3l := pow_le_pow_left₀ hl h.1 3
  have h3u := pow_le_pow_left₀ hx h.2 3
  have h4l := pow_le_pow_left₀ hl h.1 4
  have h4u := pow_le_pow_left₀ hx h.2 4
  have h5l := pow_le_pow_left₀ hl h.1 5
  have h5u := pow_le_pow_left₀ hx h.2 5
  unfold p5
  exact ⟨hlo.trans (div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)),
    (div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)).trans hhi⟩

def step (x : ℝ) : ℝ := p2 (x^2)
def gadget (x : ℝ) : ℝ := (step (step (step (step (step (p5 (x^2)))))))^4

theorem gadget_bound_one : inRange (104554190625832653/1000000000000000000) (gadget (349/1000:ℝ)) (104554190625832817/1000000000000000000) := by
  have h0 : inRange (349000000000000000/1000000000000000000) (349/1000:ℝ) (349000000000000000/1000000000000000000) := by norm_num [inRange]
  have h1 : inRange (121801000000000000/1000000000000000000) (((349/1000:ℝ))^2) (121801000000000000/1000000000000000000) :=
    pow_range 2 _ _ _ _ _ (by norm_num) h0 (by norm_num) (by norm_num)
  have h2 : inRange (545564127717151589/1000000000000000000) (p5 (((349/1000:ℝ))^2)) (545564127717151590/1000000000000000000) :=
    p5_range _ _ _ _ _ (by norm_num) h1 (by norm_num) (by norm_num)
  have h3 : inRange (297640217451776490/1000000000000000000) ((p5 (((349/1000:ℝ))^2))^2) (297640217451776492/1000000000000000000) :=
    pow_range 2 _ _ _ _ _ (by norm_num) h2 (by norm_num) (by norm_num)
  have h4 : inRange (546836365828120045/1000000000000000000) (p2 ((p5 (((349/1000:ℝ))^2))^2)) (546836365828120050/1000000000000000000) :=
    p2_range _ _ _ _ _ (by norm_num) h3 (by norm_num) (by norm_num)
  have h5 : inRange (299030010992105536/1000000000000000000) ((p2 ((p5 (((349/1000:ℝ))^2))^2))^2) (299030010992105542/1000000000000000000) :=
    pow_range 2 _ _ _ _ _ (by norm_num) h4 (by norm_num) (by norm_num)
  have h6 : inRange (548971562658192110/1000000000000000000) (p2 ((p2 ((p5 (((349/1000:ℝ))^2))^2))^2)) (548971562658192124/1000000000000000000) :=
    p2_range _ _ _ _ _ (by norm_num) h5 (by norm_num) (by norm_num)
  have h7 : inRange (301369776607377345/1000000000000000000) ((p2 ((p2 ((p5 (((349/1000:ℝ))^2))^2))^2))^2) (301369776607377362/1000000000000000000) :=
    pow_range 2 _ _ _ _ _ (by norm_num) h6 (by norm_num) (by norm_num)
  have h8 : inRange (552554486914807812/1000000000000000000) (p2 ((p2 ((p2 ((p5 (((349/1000:ℝ))^2))^2))^2))^2)) (552554486914807849/1000000000000000000) :=
    p2_range _ _ _ _ _ (by norm_num) h7 (by norm_num) (by norm_num)
  have h9 : inRange (305316461009686517/1000000000000000000) ((p2 ((p2 ((p2 ((p5 (((349/1000:ℝ))^2))^2))^2))^2))^2) (305316461009686559/1000000000000000000) :=
    pow_range 2 _ _ _ _ _ (by norm_num) h8 (by norm_num) (by norm_num)
  have h10 : inRange (558564570889558893/1000000000000000000) (p2 ((p2 ((p2 ((p2 ((p5 (((349/1000:ℝ))^2))^2))^2))^2))^2)) (558564570889558984/1000000000000000000) :=
    p2_range _ _ _ _ _ (by norm_num) h9 (by norm_num) (by norm_num)
  have h11 : inRange (311994379853037061/1000000000000000000) ((p2 ((p2 ((p2 ((p2 ((p5 (((349/1000:ℝ))^2))^2))^2))^2))^2))^2) (311994379853037164/1000000000000000000) :=
    pow_range 2 _ _ _ _ _ (by norm_num) h10 (by norm_num) (by norm_num)
  have h12 : inRange (568637322373943793/1000000000000000000) (p2 ((p2 ((p2 ((p2 ((p2 ((p5 (((349/1000:ℝ))^2))^2))^2))^2))^2))^2)) (568637322373944015/1000000000000000000) :=
    p2_range _ _ _ _ _ (by norm_num) h11 (by norm_num) (by norm_num)
  have h13 : inRange (104554190625832653/1000000000000000000) ((p2 ((p2 ((p2 ((p2 ((p2 ((p5 (((349/1000:ℝ))^2))^2))^2))^2))^2))^2))^4) (104554190625832817/1000000000000000000) :=
    pow_range 4 _ _ _ _ _ (by norm_num) h12 (by norm_num) (by norm_num)
  exact h13

theorem gadget_bound_two : inRange (142545765314437036/1000000000000000000) (gadget (219/625:ℝ)) (142545765314437283/1000000000000000000) := by
  have h0 : inRange (350400000000000000/1000000000000000000) (219/625:ℝ) (350400000000000000/1000000000000000000) := by norm_num [inRange]
  have h1 : inRange (122780160000000000/1000000000000000000) (((219/625:ℝ))^2) (122780160000000000/1000000000000000000) :=
    pow_range 2 _ _ _ _ _ (by norm_num) h0 (by norm_num) (by norm_num)
  have h2 : inRange (549045477748075466/1000000000000000000) (p5 (((219/625:ℝ))^2)) (549045477748075467/1000000000000000000) :=
    p5_range _ _ _ _ _ (by norm_num) h1 (by norm_num) (by norm_num)
  have h3 : inRange (301450936635612431/1000000000000000000) ((p5 (((219/625:ℝ))^2))^2) (301450936635612433/1000000000000000000) :=
    pow_range 2 _ _ _ _ _ (by norm_num) h2 (by norm_num) (by norm_num)
  have h4 : inRange (552678503550336731/1000000000000000000) (p2 ((p5 (((219/625:ℝ))^2))^2)) (552678503550336736/1000000000000000000) :=
    p2_range _ _ _ _ _ (by norm_num) h3 (by norm_num) (by norm_num)
  have h5 : inRange (305453528286639570/1000000000000000000) ((p2 ((p5 (((219/625:ℝ))^2))^2))^2) (305453528286639577/1000000000000000000) :=
    pow_range 2 _ _ _ _ _ (by norm_num) h4 (by norm_num) (by norm_num)
  have h6 : inRange (558772540387711477/1000000000000000000) (p2 ((p2 ((p5 (((219/625:ℝ))^2))^2))^2)) (558772540387711493/1000000000000000000) :=
    p2_range _ _ _ _ _ (by norm_num) h5 (by norm_num) (by norm_num)
  have h7 : inRange (312226751891336653/1000000000000000000) ((p2 ((p2 ((p5 (((219/625:ℝ))^2))^2))^2))^2) (312226751891336672/1000000000000000000) :=
    pow_range 2 _ _ _ _ _ (by norm_num) h6 (by norm_num) (by norm_num)
  have h8 : inRange (568985629794508107/1000000000000000000) (p2 ((p2 ((p2 ((p5 (((219/625:ℝ))^2))^2))^2))^2)) (568985629794508148/1000000000000000000) :=
    p2_range _ _ _ _ _ (by norm_num) h7 (by norm_num) (by norm_num)
  have h9 : inRange (323744646912653031/1000000000000000000) ((p2 ((p2 ((p2 ((p5 (((219/625:ℝ))^2))^2))^2))^2))^2) (323744646912653079/1000000000000000000) :=
    pow_range 2 _ _ _ _ _ (by norm_num) h8 (by norm_num) (by norm_num)
  have h10 : inRange (586063616634778956/1000000000000000000) (p2 ((p2 ((p2 ((p2 ((p5 (((219/625:ℝ))^2))^2))^2))^2))^2)) (586063616634779060/1000000000000000000) :=
    p2_range _ _ _ _ _ (by norm_num) h9 (by norm_num) (by norm_num)
  have h11 : inRange (343470562743037157/1000000000000000000) ((p2 ((p2 ((p2 ((p2 ((p5 (((219/625:ℝ))^2))^2))^2))^2))^2))^2) (343470562743037279/1000000000000000000) :=
    pow_range 2 _ _ _ _ _ (by norm_num) h10 (by norm_num) (by norm_num)
  have h12 : inRange (614452874138554376/1000000000000000000) (p2 ((p2 ((p2 ((p2 ((p2 ((p5 (((219/625:ℝ))^2))^2))^2))^2))^2))^2)) (614452874138554641/1000000000000000000) :=
    p2_range _ _ _ _ _ (by norm_num) h11 (by norm_num) (by norm_num)
  have h13 : inRange (142545765314437036/1000000000000000000) ((p2 ((p2 ((p2 ((p2 ((p2 ((p5 (((219/625:ℝ))^2))^2))^2))^2))^2))^2))^4) (142545765314437283/1000000000000000000) :=
    pow_range 4 _ _ _ _ _ (by norm_num) h12 (by norm_num) (by norm_num)
  exact h13


def even27 (a : ℝ) : ℝ := ((1+a)^27+(1-a)^27)/2
def odd27 (a : ℝ) : ℝ := ((1+a)^27-(1-a)^27)/2
def W27 (a h : ℝ) : ℝ := even27 a+h*odd27 a
def N27 (a h : ℝ) : ℝ := (1-a^2)^26*(1+26*a^2+54*a*h+27*a^2*h^2)
def F27 (a h : ℝ) : ℝ := N27 a h/(W27 a h)^2

theorem W27_mono (a l u : ℝ) (ha : 0≤a) (ha1 : a≤1) (h : l≤u) :
    W27 a l≤W27 a u := by
  have hh : 0≤odd27 a := by
    have hpow := pow_le_pow_left₀ (sub_nonneg.mpr ha1) (show 1-a≤1+a by linarith) 27
    unfold odd27
    linarith
  unfold W27
  exact add_le_add_right (mul_le_mul_of_nonneg_right h hh) _

theorem W27_pos (a h : ℝ) (ha : 0≤a) (ha1 : a≤1) (hh : 0≤h) :
    0<W27 a h := by
  have he : 0<even27 a := by unfold even27; positivity
  have ho : 0≤odd27 a := by
    have hp := pow_le_pow_left₀ (sub_nonneg.mpr ha1) (show 1-a≤1+a by linarith) 27
    unfold odd27
    linarith
  unfold W27
  positivity

theorem N27_mono (a l u : ℝ) (ha : 0≤a) (ha1 : a≤1) (hl : 0≤l) (h : l≤u) :
    N27 a l≤N27 a u := by
  unfold N27
  have ha2 : 0≤1-a^2 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha1)]
  have h1 := mul_le_mul_of_nonneg_left h ha
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl h 2) (sq_nonneg a)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem N27_nonneg (a h : ℝ) (ha : 0≤a) (ha1 : a≤1) (hh : 0≤h) :
    0≤N27 a h := by
  unfold N27
  have ha2 : 0≤1-a^2 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha1)]
  positivity

theorem F27_range (a l x u l' u' : ℝ) (ha : 0≤a) (ha1 : a≤1) (hl : 0≤l)
    (h : inRange l x u)
    (hlo : l'≤N27 a l/(W27 a u)^2)
    (hhi : N27 a u/(W27 a l)^2≤u') : inRange l' (F27 a x) u' := by
  have hx := hl.trans h.1
  have hu := hx.trans h.2
  have hpL := W27_pos a l ha ha1 hl
  have hpX := W27_pos a x ha ha1 hx
  have hpU := W27_pos a u ha ha1 hu
  have hdL := pow_le_pow_left₀ hpL.le (W27_mono a l x ha ha1 h.1) 2
  have hdU := pow_le_pow_left₀ hpX.le (W27_mono a x u ha ha1 h.2) 2
  unfold F27
  exact ⟨hlo.trans (div_le_div₀ (N27_nonneg a x ha ha1 hx) (N27_mono a l x ha ha1 hl h.1) (by positivity) hdU),
    (div_le_div₀ (N27_nonneg a u ha ha1 hu) (N27_mono a x u ha ha1 hx h.2) (by positivity) hdL).trans hhi⟩

theorem F1_bound : inRange (9292043315/1000000000000) (F27 ((349/1000:ℝ)^2) (gadget (349/1000))) (9292043316/1000000000000) := by
  apply F27_range _ (104554190625832653/1000000000000000000) _ (104554190625832817/1000000000000000000)
  · norm_num
  · norm_num
  · norm_num
  · exact gadget_bound_one
  · norm_num [N27,W27,even27,odd27]
  · norm_num [N27,W27,even27,odd27]

theorem F2_bound : inRange (9295007899/1000000000000) (F27 ((219/625:ℝ)^2) (gadget (219/625))) (9295007900/1000000000000) := by
  apply F27_range _ (142545765314437036/1000000000000000000) _ (142545765314437283/1000000000000000000)
  · norm_num
  · norm_num
  · norm_num
  · exact gadget_bound_two
  · norm_num [N27,W27,even27,odd27]
  · norm_num [N27,W27,even27,odd27]

theorem uniform_probability_drop :
    (349/1000:ℝ)<219/625 ∧
    1-F27 ((219/625:ℝ)^2) (gadget (219/625)) <
    1-F27 ((349/1000:ℝ)^2) (gadget (349/1000)) := by
  refine ⟨by norm_num,?_⟩
  have h1 := F1_bound.2
  have h2 := F2_bound.1
  linarith

end
end UniformDRC
#print axioms UniformDRC.pow_range
#print axioms UniformDRC.p2_range
#print axioms UniformDRC.p5_range
#print axioms UniformDRC.gadget_bound_one
#print axioms UniformDRC.gadget_bound_two

#print axioms UniformDRC.F27_range
#print axioms UniformDRC.F1_bound
#print axioms UniformDRC.F2_bound
#print axioms UniformDRC.uniform_probability_drop

