namespace AgrawalIV1.JointCover
open BinomialAngularKL Real

def Box.Well (b : Box) : Prop := 0 ≤ b.rl ∧ 0 ≤ b.rh ∧ 0 ≤ b.sl ∧ 0 ≤ b.sh

theorem Box.Well.rleft {b : Box} (h : b.Well) : b.rleft.Well :=
  ⟨h.1, by unfold Box.rleft Box.rmid; dsimp; linarith [h.1,h.2.1],h.2.2⟩

theorem Box.Well.rright {b : Box} (h : b.Well) : b.rright.Well :=
  ⟨by unfold Box.rright Box.rmid; dsimp; linarith [h.1,h.2.1],h.2⟩

theorem Box.Well.sleft {b : Box} (h : b.Well) : b.sleft.Well :=
  ⟨h.1,h.2.1,h.2.2.1,by unfold Box.sleft Box.smid; dsimp; linarith [h.2.2.1,h.2.2.2]⟩

theorem Box.Well.sright {b : Box} (h : b.Well) : b.sright.Well :=
  ⟨h.1,h.2.1,by unfold Box.sright Box.smid; dsimp; linarith [h.2.2.1,h.2.2.2],h.2.2.2⟩

theorem soundWell {leafCheck : Box → Bool} {F : ℝ → ℝ → Prop}
    (hleaf : ∀ b r s, b.Well → leafCheck b = true → b.Mem r s → F r s)
    (t : Tree) (b : Box) (hW : b.Well) (hc : check leafCheck b t = true)
    (r s : ℝ) (hm : b.Mem r s) (hrs : r ≤ s) : F r s := by
  induction t generalizing b with
  | leaf =>
    rcases Bool.or_eq_true_iff.mp hc with hskip | hgood
    · have hq : b.sh < b.rl := of_decide_eq_true hskip
      have hh : (b.sh:ℝ) < (b.rl:ℝ) := by exact_mod_cast hq
      exact (lt_irrefl _ (hh.trans_le (hm.1.trans (hrs.trans hm.2.2.2)))).elim
    · exact hleaf b r s hW hgood hm
  | splitR tl tr ihl ihr =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    rcases le_total r (b.rmid:ℝ) with h | h
    · exact ihl b.rleft hW.rleft hl ⟨hm.1,h,hm.2.2⟩
    · exact ihr b.rright hW.rright hr ⟨h,hm.2⟩
  | splitS tl tr ihl ihr =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    rcases le_total s (b.smid:ℝ) with h | h
    · exact ihl b.sleft hW.sleft hl ⟨hm.1,hm.2.1,hm.2.2.1,h⟩
    · exact ihr b.sright hW.sright hr ⟨hm.1,hm.2.1,h,hm.2.2.2⟩

noncomputable def guard (n : ℕ) (a p : ℝ) : ℝ :=
  let T := sqrt (a*n)
  angularKernelIntegral (T*angle p)+angularKernelIntegral (T*(π/2-angle p))+
    sqrt a*(1+angularMeshError (n:ℝ)+centeredEndpoint T p)

theorem angularMeshError_nonneg (n : ℝ) : 0 ≤ angularMeshError n := by
  unfold angularMeshError
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg ((sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩)
  intro t _
  unfold angularMeshIntegrand
  positivity

theorem leaf_sound {b : Box} {n : ℕ} {a p : ℝ} (hW : b.Well)
    (hc : leafCheck b=true) (hn : 2 ≤ n) (ha : 0 < a) (ha1 : a ≤ 1/6)
    (hp : 0 < p) (hp1 : p < 1)
    (hm : b.Mem (sqrt (a*n)*angle p) (sqrt (a*n)*(π/2-angle p))) :
    guard n a p < 2 := by
  let T := sqrt (a*n)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hT : 0 < T := sqrt_pos.2 (mul_pos ha hn0)
  have he : T^2=a*n := sq_sqrt (mul_pos ha hn0).le
  have H := angular_rate_box hT.le hm hW.1 hW.2.2.1 (by ring)
  have hN := sample_floor_sound hn ha1 he H.1 H.2.1
  have hA := aBound_sound hN ha.le ha1 (show T=√(a*n) from rfl) H.2.2
  have hM := hRat_sound (show 2 ≤ nLow b from le_max_left _ _) hN
  have hL := lRat_sound hW.1 hm.1 hm.2.1
  have hR := lRat_sound hW.2.2.1 hm.2.2.1 hm.2.2.2
  have hE := eRat_sound hT hp hp1 hW.1 hW.2.2.1 H.1 H.2.1 H.2.2 hm.1 hm.2.2.1
  have hF : 0 ≤ 1+angularMeshError (n:ℝ)+centeredEndpoint T p := by
    linarith [angularMeshError_nonneg (n:ℝ),centeredEndpoint_nonneg (T:=T) hp hp1]
  have HH : guard n a p ≤ (upper b:ℝ) := by
    unfold guard upper
    push_cast
    apply add_le_add (add_le_add hL hR)
    apply mul_le_mul hA _ hF ((sqrt_nonneg a).trans hA)
    linarith only [hM,hE]
  exact HH.trans_lt (by exact_mod_cast (of_decide_eq_true hc : upper b<2))

theorem compact_of_cert {n : ℕ} {a p : ℝ} (hc : check leafCheck root compactTree=true)
    (hn : 2 ≤ n) (ha : 0 < a) (ha1 : a ≤ 1/6) (hp : 0 < p) (hp1 : p < 1)
    (hs : max (sqrt (a*n)*angle p) (sqrt (a*n)*(π/2-angle p)) ≤ 3) :
    guard n a p < 2 := by
  let T := sqrt (a*n)
  let r := T*angle p
  let s := T*(π/2-angle p)
  have hr0 : 0 ≤ r := mul_nonneg (sqrt_nonneg _) (arcsin_nonneg.2 (sqrt_nonneg _))
  have hs0 : 0 ≤ s := mul_nonneg (sqrt_nonneg _) (sub_nonneg.2 (arcsin_le_pi_div_two _))
  have hrr : r ≤ 3 := (le_max_left _ _).trans hs
  have hss : s ≤ 3 := (le_max_right _ _).trans hs
  have hW : root.Well := by norm_num [Box.Well,root]
  have sorted {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (r' s' : ℝ)
      (hr' : r'=T*angle q) (hs' : s'=T*(π/2-angle q))
      (h0 : 0 ≤ r') (h01 : r' ≤ s') (h1 : s' ≤ 3) : guard n a q < 2 := by
    apply soundWell (F:=fun x y => (x=T*angle q → y=T*(π/2-angle q) → guard n a q < 2))
      (t:=compactTree) (b:=root) _ hW hc r' s' _ h01 hr' hs'
    · intro b x y hW hc' hm hx hy
      rw [hx,hy] at hm
      exact leaf_sound hW hc' hn ha ha1 hq hq1 hm
    · unfold Box.Mem root
      norm_num
      exact ⟨h0,h01.trans h1,h0.trans h01,h1⟩
  rcases le_total r s with h | h
  · exact sorted hp hp1 r s rfl rfl hr0 h hss
  · have e : angle (1-p)=π/2-angle p := angle_reflection hp.le hp1.le
    have e2 : π/2-angle (1-p)=angle p := by rw [e]; ring
    have H := sorted (q:=1-p) (by linarith) (by linarith) s r
      (by rw [e]) (by rw [e2]) hs0 h hrr
    unfold guard centeredEndpoint at H ⊢
    rw [e2,e,show 1-(1-p)=p by ring] at H
    linarith only [H]

#print axioms compact_of_cert
end AgrawalIV1.JointCover
