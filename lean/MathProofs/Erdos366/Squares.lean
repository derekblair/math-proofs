import MathProofs.Erdos366.Streams
import MathProofs.Erdos366.Scan
import MathProofs.Erdos366.Powers

/-!
# Square successors through `10^27`

If `x²` is cubefull, then `x = v³ u²` with `v` squarefree. A gcd with
the primorial tests `x²-1` first. Its two linear factors are coprime
away from 2, so both must pass the squarefull test after multiplication
by 4. When `v = 1`, the fourth-power factorization gives a shorter
search for `u - 1`.
-/

namespace Erdos366

namespace Squares

private def bound : ℕ := 31622776601683

private def Excluded (x : ℕ) : Prop :=
  2 ≤ x → x ≤ bound → ¬ Full 2 (x ^ 2 - 1)

private theorem factor {a b : ℕ} (hf : Full 2 (a * b))
    (hc : ∀ p : ℕ, p ∣ a → p ∣ b → p ∣ 2) : Full 2 (4 * a) := by
  intro p hp hd
  by_cases hp2 : p ∣ 2
  · exact dvd_mul_of_dvd_left (show p ^ 2 ∣ 2 ^ 2 from pow_dvd_pow_of_dvd hp2 _) _
  have hpa : p ∣ a := (hp.dvd_mul.mp hd).resolve_left
    (fun h => hp2 (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h)))
  have hpb := hp.coprime_iff_not_dvd.mpr (fun h => hp2 (hc p hpa h))
  exact dvd_mul_of_dvd_right ((hpb.pow_left 2).dvd_of_dvd_mul_right
    (hf p hp (dvd_mul_of_dvd_left hpa _))) _

private theorem neighbors {x : ℕ} (hx : 2 ≤ x) (h : Full 2 (x ^ 2 - 1)) :
    Full 2 (4 * (x - 1)) ∧ Full 2 (4 * (x + 1)) := by
  have he : x ^ 2 - 1 = (x - 1) * (x + 1) := by
    zify [show 1 ≤ x by omega, show 1 ≤ x ^ 2 by nlinarith]
    ring
  rw [he] at h
  have hc (p : ℕ) (hl : p ∣ x - 1) (hr : p ∣ x + 1) : p ∣ 2 := by
    rw [show x + 1 = x - 1 + 2 by omega] at hr
    exact (Nat.dvd_add_iff_right hl).mpr hr
  exact ⟨factor h hc, factor (mul_comm (x - 1) (x + 1) ▸ h) (fun p hl hr => hc p hr hl)⟩

private def gate (P x : ℕ) (rest : Bool) : Bool :=
  let n := Nat.sub (Nat.pow x 2) 1
  let g := Nat.gcd n P
  bif Nat.beq (Nat.mod n (Nat.mul g g)) 0 then
    bif accepts isPower P (Nat.mul 4 (Nat.sub x 1)) then
      bif accepts isPower P (Nat.mul 4 (Nat.add x 1)) then false else rest
    else rest
  else rest

private theorem gate_spec {x : ℕ} {z : Bool} (h : gate (primorial 1000) x z = true) :
    z = true ∧ Excluded x := by
  let n := x ^ 2 - 1
  let g := n.gcd (primorial 1000)
  change (bif Nat.beq (n % (g * g)) 0 then
    bif accepts isPower (primorial 1000) (4 * (x - 1)) then
      bif accepts isPower (primorial 1000) (4 * (x + 1)) then false else z
    else z
  else z) = true at h
  constructor
  · revert h
    cases Nat.beq (n % (g * g)) 0 <;>
      cases accepts isPower (primorial 1000) (4 * (x - 1)) <;>
      cases accepts isPower (primorial 1000) (4 * (x + 1)) <;> simp
  intro hx hu hf
  have hn : 0 < n := Nat.sub_pos_of_lt (by nlinarith)
  have hd : Nat.beq (n % (g * g)) 0 = true := by
    have hh : g = detected 0 1000 n := by rw [detected, ← Nat.gcd_rec, ← primorial_eq]
    rw [Nat.beq_eq, ← Nat.dvd_iff_mod_eq_zero, ← pow_two, hh, detected_sq_dvd_iff hn]
    exact fun p hp hpn _ _ => hf p hp hpn
  have ha (y : ℕ) (hl : 0 < y) (hh : y ≤ bound + 1) (hy : Full 2 (4 * y)) :
      accepts isPower (primorial 1000) (4 * y) = true := by
    unfold bound at hh
    exact (accepts_iff (fun _ => isPower_iff) (by omega) (by omega) (by omega)).mpr hy
  obtain ⟨hl, hr⟩ := neighbors hx hf
  simp [hd, ha _ (by omega) (by omega) hl, ha _ (by omega) (by omega) hr] at h

private def run (P A i d : ℕ) : Bool :=
  let f := fun u => gate P (Nat.mul A (Nat.pow u 2))
  let k := Nat.div d 16
  let blocks := chunks 16 (four 4 (four 1 f)) i true k
  chunks 1 f (Nat.add i (Nat.mul k 16)) blocks (Nat.mod d 16)

private theorem run_spec {A i d u : ℕ} (ht : run (primorial 1000) A i d = true)
    (hl : i ≤ u) (hu : u < i + d) : Excluded (A * u ^ 2) := by
  let f := fun a => gate (primorial 1000) (Nat.mul A (Nat.pow a 2))
  have h : Covers (fun a => Excluded (A * a ^ 2)) 1 f := by
    intro a z hz
    have hh := gate_spec hz
    exact ⟨hh.1, fun b hl hr => (show b = a by omega).symm ▸ hh.2⟩
  change chunks 1 f (i + d / 16 * 16)
    (chunks 16 (four 4 (four 1 f)) i true (d / 16)) (d % 16) = true at ht
  obtain ⟨ht', hend⟩ := h.groups (d % 16) ht
  have hstart := (h.quad.quad.groups (d / 16) ht').2
  by_cases hmid : u < i + d / 16 * 16
  · exact hstart u hl hmid
  · exact hend u (by omega) (by omega)

private def slice (P lo hi : ℕ) : Bool :=
  scan (inside 3 (lo ^ 2) bound)
    (fun v => !clean P v || run P (Nat.pow v 3) lo (hi - lo)) 2 15

private def Clear (lo hi : ℕ) : Prop :=
  ∀ v u : ℕ, 2 ≤ v → Squarefree v → 0 < u → lo ≤ u → u < hi → Excluded (v ^ 3 * u ^ 2)

private theorem Clear.join {lo mid hi : ℕ} (l : Clear lo mid) (r : Clear mid hi) :
    Clear lo hi := by
  intro v u hv hs hu hlo hhi
  rcases lt_or_ge u mid with h | h
  · exact l v u hv hs hu hlo h
  · exact r v u hv hs hu h hhi

private theorem slice_spec {lo hi : ℕ} (ht : slice (primorial 1000) lo hi = true) :
    Clear lo hi := by
  intro v u hv hs hu hlo hhi hx hbound
  have hv3 : v ^ 3 ≤ bound :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < u ^ 2)).trans hbound
  have hv' : v < 31623 :=
    (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp (hv3.trans_lt (by decide))
  have hkeep : inside 3 (lo ^ 2) bound v = true := by
    apply inside_iff.mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlo 2)).trans hbound
  have hfirst := inside_mono _ _ _ 2 v hv hkeep
  have hr := (scan_iff (inside_mono _ _ _) hfirst 15).mp ht v hv (by omega) hkeep
  have hc := (clean_iff (D := 1000) (by omega : 0 < v) (by omega)).mpr hs
  simp only [hc, Bool.not_true, Bool.false_or, Nat.pow_eq] at hr
  exact run_spec hr hlo (by omega) hx hbound

/-- For fourth powers write `u-1 = t b³ a²` with `t` equal to 1 or 2.
Both strips are small enough to check together. -/
private def fourth (P t : ℕ) : Bool :=
  scan (inside 3 t 5623412) (fun b =>
    scan (inside 2 (t * b ^ 3) 5623412) (fun a =>
      gate P ((t * b ^ 3 * a ^ 2 + 1) ^ 2) true) 1 12) 1 8

private theorem fourth_spec (ht : (fourth (primorial 1000) 1 && fourth (primorial 1000) 2) = true)
    (u : ℕ) : Excluded (u ^ 2) := by
  intro hx hb hf
  have hu : 2 ≤ u := by nlinarith
  have hm : u < 5623414 :=
    (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (hb.trans_lt (by decide))
  have h4 : Full 2 (u ^ 4 - 1) := by rw [show 4 = 2 * 2 from rfl, pow_mul]; exact hf
  have hs := ((full_fourth_strip_iff hu).mp h4).1
  obtain ⟨r, i, b, hi, hbp, _, _, _, he⟩ :=
    (full_strip_prime_iff Nat.prime_two (by omega)).mp hs
  let a := 2 ^ (r / 2) * i
  let t := 2 ^ (r % 2)
  have heq : u - 1 = t * b ^ 3 * a ^ 2 := by
    have hp : 2 ^ r = 2 ^ (r % 2) * (2 ^ (r / 2)) ^ 2 := by
      rw [← pow_mul, ← pow_add, show r % 2 + r / 2 * 2 = r by omega]
    rw [he, hp]
    dsimp only [t, a]
    ring
  have hr : fourth (primorial 1000) t = true := by
    rw [Bool.and_eq_true] at ht
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · simpa [t, h] using ht.1
    · simpa [t, h] using ht.2
  have htpos : 0 < t := by unfold t; positivity
  have hap : 0 < a := by unfold a; positivity
  have ha2 : t * b ^ 3 * a ^ 2 ≤ 5623412 := by omega
  have hb3 : t * b ^ 3 ≤ 5623412 :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < a ^ 2)).trans ha2
  have hbhi : b < 178 := (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
    (((Nat.le_mul_of_pos_left _ htpos).trans hb3).trans_lt (by decide))
  have hahi : a < 2372 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    (((Nat.le_mul_of_pos_left _ (by positivity : 0 < t * b ^ 3)).trans ha2).trans_lt (by decide))
  have h₁ := inside_iff.mpr hb3
  have h₂ := inside_iff.mpr ha2
  have hrow := (scan_iff (inside_mono _ _ _) (inside_mono _ _ _ 1 b hbp h₁) 8).mp hr
    b hbp (by omega) h₁
  have hpass := (scan_iff (inside_mono _ _ _) (inside_mono _ _ _ 1 a hap h₂) 12).mp hrow
    a hap (by omega) h₂
  have h := (gate_spec hpass).2
  rw [show t * b ^ 3 * a ^ 2 + 1 = u by omega] at h
  exact h hx hb hf

private theorem conclude (hc : Clear 1 1988177)
    (h4 : (fourth (primorial 1000) 1 && fourth (primorial 1000) 2) = true)
    {x : ℕ} (hx : 2 ≤ x) (hu : x ^ 2 ≤ 10 ^ 27) (hf : Full 3 (x ^ 2)) :
    ¬ Full 2 (x ^ 2 - 1) := by
  have hpos : 0 < x := by omega
  have h2 : Full 2 x := by
    apply (full_iff_factorization hpos).mpr
    intro p
    have hp := (full_iff_factorization (by positivity : 0 < x ^ 2)).mp hf p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hp
    omega
  have hb : x ≤ bound := Nat.le_of_lt_succ
    ((Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (hu.trans_lt (by decide)))
  obtain ⟨u, v, hpu, hpv, hsv, he⟩ := (full_two_iff hpos).mp h2
  rw [he, mul_comm (u ^ 2)] at hx hb ⊢
  by_cases hv : v = 1
  · simp only [hv, one_pow, one_mul] at hx hb ⊢
    exact fourth_spec h4 u hx hb
  have hv' : 2 ≤ v := by omega
  have hu' : u < 1988177 := by
    by_contra! h
    have hlarge := Nat.mul_le_mul (Nat.pow_le_pow_left hv' 3) (Nat.pow_le_pow_left h 2)
    exact (by decide : ¬ 2 ^ 3 * 1988177 ^ 2 ≤ bound) (hlarge.trans hb)
  exact hc v u hv' hsv hpu hpu hu' hx hb

section Evaluation

set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

private def table : ℕ :=
  0xbe0f0c31d0243c3e18b15e7eb8fd4a97f3ae4a5a61753efe596658ed204dbc89152cce4f6d45ff31e75e47af0d9ee0769cc2359ed51b3d07670fa3841bfb1ab25c81a32286bc76a00d1099cda6579441ac501c02fc26f0af5f8cc3be08a0bf94463ca1907448cce8674a9e295c0ae0e69e87c82733ac3152cbb92ef1bcbd031323b19855bf71377f659746fb77fab5061f6f26bf8cac3eb81bfac313af73f48414820594f2bbfa1772ed42696

private theorem table_eq : primorial 1000 = table := by decide +kernel

private theorem interval {lo hi : ℕ} (h : slice table lo hi = true) : Clear lo hi := by
  rw [← table_eq] at h
  exact slice_spec h

private theorem fourth_checked :
    (fourth (primorial 1000) 1 && fourth (primorial 1000) 2) = true := by
  rw [table_eq]
  decide +kernel

-- At a left endpoint lo, keep the squarefree v ≥ 2 with v³ lo² ≤ bound.
-- Choose the longest interval testing at most 19,223 pairs with these v,
-- truncating the last interval at the first impossible u.
private theorem p001 : Clear 1 2 := interval (by decide +kernel)
private theorem p002 : Clear 2 3 := interval (by decide +kernel)
private theorem p003 : Clear 3 5 := interval (by decide +kernel)
private theorem p004 : Clear 5 7 := interval (by decide +kernel)
private theorem p005 : Clear 7 10 := interval (by decide +kernel)
private theorem p006 : Clear 10 14 := interval (by decide +kernel)
private theorem p007 : Clear 14 19 := interval (by decide +kernel)
private theorem p008 : Clear 19 26 := interval (by decide +kernel)
private theorem p009 : Clear 26 34 := interval (by decide +kernel)
private theorem p010 : Clear 34 44 := interval (by decide +kernel)
private theorem p011 : Clear 44 56 := interval (by decide +kernel)
private theorem p012 : Clear 56 70 := interval (by decide +kernel)
private theorem p013 : Clear 70 87 := interval (by decide +kernel)
private theorem p014 : Clear 87 106 := interval (by decide +kernel)
private theorem p015 : Clear 106 128 := interval (by decide +kernel)
private theorem p016 : Clear 128 153 := interval (by decide +kernel)
private theorem p017 : Clear 153 181 := interval (by decide +kernel)
private theorem p018 : Clear 181 213 := interval (by decide +kernel)
private theorem p019 : Clear 213 248 := interval (by decide +kernel)
private theorem p020 : Clear 248 287 := interval (by decide +kernel)
private theorem p021 : Clear 287 330 := interval (by decide +kernel)
private theorem p022 : Clear 330 377 := interval (by decide +kernel)
private theorem p023 : Clear 377 429 := interval (by decide +kernel)
private theorem p024 : Clear 429 485 := interval (by decide +kernel)
private theorem p025 : Clear 485 546 := interval (by decide +kernel)
private theorem p026 : Clear 546 612 := interval (by decide +kernel)
private theorem p027 : Clear 612 683 := interval (by decide +kernel)
private theorem p028 : Clear 683 760 := interval (by decide +kernel)
private theorem p029 : Clear 760 844 := interval (by decide +kernel)
private theorem p030 : Clear 844 933 := interval (by decide +kernel)
private theorem p031 : Clear 933 1027 := interval (by decide +kernel)
private theorem p032 : Clear 1027 1128 := interval (by decide +kernel)
private theorem p033 : Clear 1128 1235 := interval (by decide +kernel)
private theorem p034 : Clear 1235 1349 := interval (by decide +kernel)
private theorem p035 : Clear 1349 1469 := interval (by decide +kernel)
private theorem p036 : Clear 1469 1598 := interval (by decide +kernel)
private theorem p037 : Clear 1598 1732 := interval (by decide +kernel)
private theorem p038 : Clear 1732 1874 := interval (by decide +kernel)
private theorem p039 : Clear 1874 2026 := interval (by decide +kernel)
private theorem p040 : Clear 2026 2186 := interval (by decide +kernel)
private theorem p041 : Clear 2186 2354 := interval (by decide +kernel)
private theorem p042 : Clear 2354 2533 := interval (by decide +kernel)
private theorem p043 : Clear 2533 2719 := interval (by decide +kernel)
private theorem p044 : Clear 2719 2915 := interval (by decide +kernel)
private theorem p045 : Clear 2915 3121 := interval (by decide +kernel)
private theorem p046 : Clear 3121 3334 := interval (by decide +kernel)
private theorem p047 : Clear 3334 3557 := interval (by decide +kernel)
private theorem p048 : Clear 3557 3791 := interval (by decide +kernel)
private theorem p049 : Clear 3791 4034 := interval (by decide +kernel)
private theorem p050 : Clear 4034 4286 := interval (by decide +kernel)
private theorem p051 : Clear 4286 4545 := interval (by decide +kernel)
private theorem p052 : Clear 4545 4811 := interval (by decide +kernel)
private theorem p053 : Clear 4811 5093 := interval (by decide +kernel)
private theorem p054 : Clear 5093 5388 := interval (by decide +kernel)
private theorem p055 : Clear 5388 5698 := interval (by decide +kernel)
private theorem p056 : Clear 5698 6018 := interval (by decide +kernel)
private theorem p057 : Clear 6018 6343 := interval (by decide +kernel)
private theorem p058 : Clear 6343 6686 := interval (by decide +kernel)
private theorem p059 : Clear 6686 7035 := interval (by decide +kernel)
private theorem p060 : Clear 7035 7397 := interval (by decide +kernel)
private theorem p061 : Clear 7397 7773 := interval (by decide +kernel)
private theorem p062 : Clear 7773 8165 := interval (by decide +kernel)
private theorem p063 : Clear 8165 8574 := interval (by decide +kernel)
private theorem p064 : Clear 8574 8991 := interval (by decide +kernel)
private theorem p065 : Clear 8991 9418 := interval (by decide +kernel)
private theorem p066 : Clear 9418 9865 := interval (by decide +kernel)
private theorem p067 : Clear 9865 10333 := interval (by decide +kernel)
private theorem p068 : Clear 10333 10813 := interval (by decide +kernel)
private theorem p069 : Clear 10813 11318 := interval (by decide +kernel)
private theorem p070 : Clear 11318 11823 := interval (by decide +kernel)
private theorem p071 : Clear 11823 12356 := interval (by decide +kernel)
private theorem p072 : Clear 12356 12889 := interval (by decide +kernel)
private theorem p073 : Clear 12889 13454 := interval (by decide +kernel)
private theorem p074 : Clear 13454 14036 := interval (by decide +kernel)
private theorem p075 : Clear 14036 14636 := interval (by decide +kernel)
private theorem p076 : Clear 14636 15256 := interval (by decide +kernel)
private theorem p077 : Clear 15256 15876 := interval (by decide +kernel)
private theorem p078 : Clear 15876 16516 := interval (by decide +kernel)
private theorem p079 : Clear 16516 17156 := interval (by decide +kernel)
private theorem p080 : Clear 17156 17796 := interval (by decide +kernel)
private theorem p081 : Clear 17796 18458 := interval (by decide +kernel)
private theorem p082 : Clear 18458 19144 := interval (by decide +kernel)
private theorem p083 : Clear 19144 19830 := interval (by decide +kernel)
private theorem p084 : Clear 19830 20516 := interval (by decide +kernel)
private theorem p085 : Clear 20516 21227 := interval (by decide +kernel)
private theorem p086 : Clear 21227 21966 := interval (by decide +kernel)
private theorem p087 : Clear 21966 22734 := interval (by decide +kernel)
private theorem p088 : Clear 22734 23502 := interval (by decide +kernel)
private theorem p089 : Clear 23502 24302 := interval (by decide +kernel)
private theorem p090 : Clear 24302 25137 := interval (by decide +kernel)
private theorem p091 : Clear 25137 26010 := interval (by decide +kernel)
private theorem p092 : Clear 26010 26883 := interval (by decide +kernel)
private theorem p093 : Clear 26883 27756 := interval (by decide +kernel)
private theorem p094 : Clear 27756 28671 := interval (by decide +kernel)
private theorem p095 : Clear 28671 29632 := interval (by decide +kernel)
private theorem p096 : Clear 29632 30593 := interval (by decide +kernel)
private theorem p097 : Clear 30593 31604 := interval (by decide +kernel)
private theorem p098 : Clear 31604 32615 := interval (by decide +kernel)
private theorem p099 : Clear 32615 33682 := interval (by decide +kernel)
private theorem p100 : Clear 33682 34749 := interval (by decide +kernel)
private theorem p101 : Clear 34749 35879 := interval (by decide +kernel)
private theorem p102 : Clear 35879 37009 := interval (by decide +kernel)
private theorem p103 : Clear 37009 38210 := interval (by decide +kernel)
private theorem p104 : Clear 38210 39411 := interval (by decide +kernel)
private theorem p105 : Clear 39411 40612 := interval (by decide +kernel)
private theorem p106 : Clear 40612 41813 := interval (by decide +kernel)
private theorem p107 : Clear 41813 43014 := interval (by decide +kernel)
private theorem p108 : Clear 43014 44295 := interval (by decide +kernel)
private theorem p109 : Clear 44295 45576 := interval (by decide +kernel)
private theorem p110 : Clear 45576 46857 := interval (by decide +kernel)
private theorem p111 : Clear 46857 48138 := interval (by decide +kernel)
private theorem p112 : Clear 48138 49419 := interval (by decide +kernel)
private theorem p113 : Clear 49419 50700 := interval (by decide +kernel)
private theorem p114 : Clear 50700 51981 := interval (by decide +kernel)
private theorem p115 : Clear 51981 53354 := interval (by decide +kernel)
private theorem p116 : Clear 53354 54727 := interval (by decide +kernel)
private theorem p117 : Clear 54727 56205 := interval (by decide +kernel)
private theorem p118 : Clear 56205 57683 := interval (by decide +kernel)
private theorem p119 : Clear 57683 59161 := interval (by decide +kernel)
private theorem p120 : Clear 59161 60762 := interval (by decide +kernel)
private theorem p121 : Clear 60762 62363 := interval (by decide +kernel)
private theorem p122 : Clear 62363 63964 := interval (by decide +kernel)
private theorem p123 : Clear 63964 65565 := interval (by decide +kernel)
private theorem p124 : Clear 65565 67166 := interval (by decide +kernel)
private theorem p125 : Clear 67166 68767 := interval (by decide +kernel)
private theorem p126 : Clear 68767 70514 := interval (by decide +kernel)
private theorem p127 : Clear 70514 72261 := interval (by decide +kernel)
private theorem p128 : Clear 72261 74008 := interval (by decide +kernel)
private theorem p129 : Clear 74008 75755 := interval (by decide +kernel)
private theorem p130 : Clear 75755 77502 := interval (by decide +kernel)
private theorem p131 : Clear 77502 79249 := interval (by decide +kernel)
private theorem p132 : Clear 79249 80996 := interval (by decide +kernel)
private theorem p133 : Clear 80996 82918 := interval (by decide +kernel)
private theorem p134 : Clear 82918 84840 := interval (by decide +kernel)
private theorem p135 : Clear 84840 86762 := interval (by decide +kernel)
private theorem p136 : Clear 86762 88684 := interval (by decide +kernel)
private theorem p137 : Clear 88684 90606 := interval (by decide +kernel)
private theorem p138 : Clear 90606 92528 := interval (by decide +kernel)
private theorem p139 : Clear 92528 94450 := interval (by decide +kernel)
private theorem p140 : Clear 94450 96372 := interval (by decide +kernel)
private theorem p141 : Clear 96372 98294 := interval (by decide +kernel)
private theorem p142 : Clear 98294 100429 := interval (by decide +kernel)
private theorem p143 : Clear 100429 102564 := interval (by decide +kernel)
private theorem p144 : Clear 102564 104699 := interval (by decide +kernel)
private theorem p145 : Clear 104699 106834 := interval (by decide +kernel)
private theorem p146 : Clear 106834 108969 := interval (by decide +kernel)
private theorem p147 : Clear 108969 111371 := interval (by decide +kernel)
private theorem p148 : Clear 111371 113773 := interval (by decide +kernel)
private theorem p149 : Clear 113773 116175 := interval (by decide +kernel)
private theorem p150 : Clear 116175 118577 := interval (by decide +kernel)
private theorem p151 : Clear 118577 120979 := interval (by decide +kernel)
private theorem p152 : Clear 120979 123725 := interval (by decide +kernel)
private theorem p153 : Clear 123725 126471 := interval (by decide +kernel)
private theorem p154 : Clear 126471 129217 := interval (by decide +kernel)
private theorem p155 : Clear 129217 131963 := interval (by decide +kernel)
private theorem p156 : Clear 131963 134709 := interval (by decide +kernel)
private theorem p157 : Clear 134709 137455 := interval (by decide +kernel)
private theorem p158 : Clear 137455 140201 := interval (by decide +kernel)
private theorem p159 : Clear 140201 142947 := interval (by decide +kernel)
private theorem p160 : Clear 142947 145693 := interval (by decide +kernel)
private theorem p161 : Clear 145693 148439 := interval (by decide +kernel)
private theorem p162 : Clear 148439 151185 := interval (by decide +kernel)
private theorem p163 : Clear 151185 153931 := interval (by decide +kernel)
private theorem p164 : Clear 153931 156677 := interval (by decide +kernel)
private theorem p165 : Clear 156677 159880 := interval (by decide +kernel)
private theorem p166 : Clear 159880 163083 := interval (by decide +kernel)
private theorem p167 : Clear 163083 166286 := interval (by decide +kernel)
private theorem p168 : Clear 166286 169489 := interval (by decide +kernel)
private theorem p169 : Clear 169489 172692 := interval (by decide +kernel)
private theorem p170 : Clear 172692 175895 := interval (by decide +kernel)
private theorem p171 : Clear 175895 179098 := interval (by decide +kernel)
private theorem p172 : Clear 179098 182942 := interval (by decide +kernel)
private theorem p173 : Clear 182942 186786 := interval (by decide +kernel)
private theorem p174 : Clear 186786 190630 := interval (by decide +kernel)
private theorem p175 : Clear 190630 194474 := interval (by decide +kernel)
private theorem p176 : Clear 194474 198318 := interval (by decide +kernel)
private theorem p177 : Clear 198318 202162 := interval (by decide +kernel)
private theorem p178 : Clear 202162 206006 := interval (by decide +kernel)
private theorem p179 : Clear 206006 209850 := interval (by decide +kernel)
private theorem p180 : Clear 209850 213694 := interval (by decide +kernel)
private theorem p181 : Clear 213694 217538 := interval (by decide +kernel)
private theorem p182 : Clear 217538 221382 := interval (by decide +kernel)
private theorem p183 : Clear 221382 225226 := interval (by decide +kernel)
private theorem p184 : Clear 225226 229070 := interval (by decide +kernel)
private theorem p185 : Clear 229070 232914 := interval (by decide +kernel)
private theorem p186 : Clear 232914 236758 := interval (by decide +kernel)
private theorem p187 : Clear 236758 240602 := interval (by decide +kernel)
private theorem p188 : Clear 240602 244446 := interval (by decide +kernel)
private theorem p189 : Clear 244446 248290 := interval (by decide +kernel)
private theorem p190 : Clear 248290 252134 := interval (by decide +kernel)
private theorem p191 : Clear 252134 255978 := interval (by decide +kernel)
private theorem p192 : Clear 255978 259822 := interval (by decide +kernel)
private theorem p193 : Clear 259822 263666 := interval (by decide +kernel)
private theorem p194 : Clear 263666 267510 := interval (by decide +kernel)
private theorem p195 : Clear 267510 271354 := interval (by decide +kernel)
private theorem p196 : Clear 271354 275198 := interval (by decide +kernel)
private theorem p197 : Clear 275198 279042 := interval (by decide +kernel)
private theorem p198 : Clear 279042 282886 := interval (by decide +kernel)
private theorem p199 : Clear 282886 286730 := interval (by decide +kernel)
private theorem p200 : Clear 286730 290574 := interval (by decide +kernel)
private theorem p201 : Clear 290574 294418 := interval (by decide +kernel)
private theorem p202 : Clear 294418 298262 := interval (by decide +kernel)
private theorem p203 : Clear 298262 302106 := interval (by decide +kernel)
private theorem p204 : Clear 302106 305950 := interval (by decide +kernel)
private theorem p205 : Clear 305950 310755 := interval (by decide +kernel)
private theorem p206 : Clear 310755 315560 := interval (by decide +kernel)
private theorem p207 : Clear 315560 320365 := interval (by decide +kernel)
private theorem p208 : Clear 320365 325170 := interval (by decide +kernel)
private theorem p209 : Clear 325170 329975 := interval (by decide +kernel)
private theorem p210 : Clear 329975 334780 := interval (by decide +kernel)
private theorem p211 : Clear 334780 339585 := interval (by decide +kernel)
private theorem p212 : Clear 339585 344390 := interval (by decide +kernel)
private theorem p213 : Clear 344390 349195 := interval (by decide +kernel)
private theorem p214 : Clear 349195 354000 := interval (by decide +kernel)
private theorem p215 : Clear 354000 358805 := interval (by decide +kernel)
private theorem p216 : Clear 358805 363610 := interval (by decide +kernel)
private theorem p217 : Clear 363610 368415 := interval (by decide +kernel)
private theorem p218 : Clear 368415 373220 := interval (by decide +kernel)
private theorem p219 : Clear 373220 378025 := interval (by decide +kernel)
private theorem p220 : Clear 378025 382830 := interval (by decide +kernel)
private theorem p221 : Clear 382830 389237 := interval (by decide +kernel)
private theorem p222 : Clear 389237 395644 := interval (by decide +kernel)
private theorem p223 : Clear 395644 402051 := interval (by decide +kernel)
private theorem p224 : Clear 402051 408458 := interval (by decide +kernel)
private theorem p225 : Clear 408458 414865 := interval (by decide +kernel)
private theorem p226 : Clear 414865 421272 := interval (by decide +kernel)
private theorem p227 : Clear 421272 427679 := interval (by decide +kernel)
private theorem p228 : Clear 427679 434086 := interval (by decide +kernel)
private theorem p229 : Clear 434086 440493 := interval (by decide +kernel)
private theorem p230 : Clear 440493 446900 := interval (by decide +kernel)
private theorem p231 : Clear 446900 453307 := interval (by decide +kernel)
private theorem p232 : Clear 453307 459714 := interval (by decide +kernel)
private theorem p233 : Clear 459714 466121 := interval (by decide +kernel)
private theorem p234 : Clear 466121 472528 := interval (by decide +kernel)
private theorem p235 : Clear 472528 478935 := interval (by decide +kernel)
private theorem p236 : Clear 478935 485342 := interval (by decide +kernel)
private theorem p237 : Clear 485342 491749 := interval (by decide +kernel)
private theorem p238 : Clear 491749 498156 := interval (by decide +kernel)
private theorem p239 : Clear 498156 504563 := interval (by decide +kernel)
private theorem p240 : Clear 504563 514174 := interval (by decide +kernel)
private theorem p241 : Clear 514174 523785 := interval (by decide +kernel)
private theorem p242 : Clear 523785 533396 := interval (by decide +kernel)
private theorem p243 : Clear 533396 543007 := interval (by decide +kernel)
private theorem p244 : Clear 543007 552618 := interval (by decide +kernel)
private theorem p245 : Clear 552618 562229 := interval (by decide +kernel)
private theorem p246 : Clear 562229 571840 := interval (by decide +kernel)
private theorem p247 : Clear 571840 581451 := interval (by decide +kernel)
private theorem p248 : Clear 581451 591062 := interval (by decide +kernel)
private theorem p249 : Clear 591062 600673 := interval (by decide +kernel)
private theorem p250 : Clear 600673 610284 := interval (by decide +kernel)
private theorem p251 : Clear 610284 619895 := interval (by decide +kernel)
private theorem p252 : Clear 619895 629506 := interval (by decide +kernel)
private theorem p253 : Clear 629506 639117 := interval (by decide +kernel)
private theorem p254 : Clear 639117 648728 := interval (by decide +kernel)
private theorem p255 : Clear 648728 658339 := interval (by decide +kernel)
private theorem p256 : Clear 658339 667950 := interval (by decide +kernel)
private theorem p257 : Clear 667950 677561 := interval (by decide +kernel)
private theorem p258 : Clear 677561 687172 := interval (by decide +kernel)
private theorem p259 : Clear 687172 696783 := interval (by decide +kernel)
private theorem p260 : Clear 696783 706394 := interval (by decide +kernel)
private theorem p261 : Clear 706394 716005 := interval (by decide +kernel)
private theorem p262 : Clear 716005 725616 := interval (by decide +kernel)
private theorem p263 : Clear 725616 735227 := interval (by decide +kernel)
private theorem p264 : Clear 735227 744838 := interval (by decide +kernel)
private theorem p265 : Clear 744838 754449 := interval (by decide +kernel)
private theorem p266 : Clear 754449 764060 := interval (by decide +kernel)
private theorem p267 : Clear 764060 773671 := interval (by decide +kernel)
private theorem p268 : Clear 773671 783282 := interval (by decide +kernel)
private theorem p269 : Clear 783282 792893 := interval (by decide +kernel)
private theorem p270 : Clear 792893 802504 := interval (by decide +kernel)
private theorem p271 : Clear 802504 812115 := interval (by decide +kernel)
private theorem p272 : Clear 812115 821726 := interval (by decide +kernel)
private theorem p273 : Clear 821726 831337 := interval (by decide +kernel)
private theorem p274 : Clear 831337 840948 := interval (by decide +kernel)
private theorem p275 : Clear 840948 850559 := interval (by decide +kernel)
private theorem p276 : Clear 850559 860170 := interval (by decide +kernel)
private theorem p277 : Clear 860170 869781 := interval (by decide +kernel)
private theorem p278 : Clear 869781 879392 := interval (by decide +kernel)
private theorem p279 : Clear 879392 889003 := interval (by decide +kernel)
private theorem p280 : Clear 889003 898614 := interval (by decide +kernel)
private theorem p281 : Clear 898614 908225 := interval (by decide +kernel)
private theorem p282 : Clear 908225 917836 := interval (by decide +kernel)
private theorem p283 : Clear 917836 927447 := interval (by decide +kernel)
private theorem p284 : Clear 927447 937058 := interval (by decide +kernel)
private theorem p285 : Clear 937058 946669 := interval (by decide +kernel)
private theorem p286 : Clear 946669 956280 := interval (by decide +kernel)
private theorem p287 : Clear 956280 965891 := interval (by decide +kernel)
private theorem p288 : Clear 965891 975502 := interval (by decide +kernel)
private theorem p289 : Clear 975502 985113 := interval (by decide +kernel)
private theorem p290 : Clear 985113 994724 := interval (by decide +kernel)
private theorem p291 : Clear 994724 1004335 := interval (by decide +kernel)
private theorem p292 : Clear 1004335 1013946 := interval (by decide +kernel)
private theorem p293 : Clear 1013946 1023557 := interval (by decide +kernel)
private theorem p294 : Clear 1023557 1033168 := interval (by decide +kernel)
private theorem p295 : Clear 1033168 1042779 := interval (by decide +kernel)
private theorem p296 : Clear 1042779 1052390 := interval (by decide +kernel)
private theorem p297 : Clear 1052390 1062001 := interval (by decide +kernel)
private theorem p298 : Clear 1062001 1071612 := interval (by decide +kernel)
private theorem p299 : Clear 1071612 1081223 := interval (by decide +kernel)
private theorem p300 : Clear 1081223 1090834 := interval (by decide +kernel)
private theorem p301 : Clear 1090834 1110057 := interval (by decide +kernel)
private theorem p302 : Clear 1110057 1129280 := interval (by decide +kernel)
private theorem p303 : Clear 1129280 1148503 := interval (by decide +kernel)
private theorem p304 : Clear 1148503 1167726 := interval (by decide +kernel)
private theorem p305 : Clear 1167726 1186949 := interval (by decide +kernel)
private theorem p306 : Clear 1186949 1206172 := interval (by decide +kernel)
private theorem p307 : Clear 1206172 1225395 := interval (by decide +kernel)
private theorem p308 : Clear 1225395 1244618 := interval (by decide +kernel)
private theorem p309 : Clear 1244618 1263841 := interval (by decide +kernel)
private theorem p310 : Clear 1263841 1283064 := interval (by decide +kernel)
private theorem p311 : Clear 1283064 1302287 := interval (by decide +kernel)
private theorem p312 : Clear 1302287 1321510 := interval (by decide +kernel)
private theorem p313 : Clear 1321510 1340733 := interval (by decide +kernel)
private theorem p314 : Clear 1340733 1359956 := interval (by decide +kernel)
private theorem p315 : Clear 1359956 1379179 := interval (by decide +kernel)
private theorem p316 : Clear 1379179 1398402 := interval (by decide +kernel)
private theorem p317 : Clear 1398402 1417625 := interval (by decide +kernel)
private theorem p318 : Clear 1417625 1436848 := interval (by decide +kernel)
private theorem p319 : Clear 1436848 1456071 := interval (by decide +kernel)
private theorem p320 : Clear 1456071 1475294 := interval (by decide +kernel)
private theorem p321 : Clear 1475294 1494517 := interval (by decide +kernel)
private theorem p322 : Clear 1494517 1513740 := interval (by decide +kernel)
private theorem p323 : Clear 1513740 1532963 := interval (by decide +kernel)
private theorem p324 : Clear 1532963 1552186 := interval (by decide +kernel)
private theorem p325 : Clear 1552186 1571409 := interval (by decide +kernel)
private theorem p326 : Clear 1571409 1590632 := interval (by decide +kernel)
private theorem p327 : Clear 1590632 1609855 := interval (by decide +kernel)
private theorem p328 : Clear 1609855 1629078 := interval (by decide +kernel)
private theorem p329 : Clear 1629078 1648301 := interval (by decide +kernel)
private theorem p330 : Clear 1648301 1667524 := interval (by decide +kernel)
private theorem p331 : Clear 1667524 1686747 := interval (by decide +kernel)
private theorem p332 : Clear 1686747 1705970 := interval (by decide +kernel)
private theorem p333 : Clear 1705970 1725193 := interval (by decide +kernel)
private theorem p334 : Clear 1725193 1744416 := interval (by decide +kernel)
private theorem p335 : Clear 1744416 1763639 := interval (by decide +kernel)
private theorem p336 : Clear 1763639 1782862 := interval (by decide +kernel)
private theorem p337 : Clear 1782862 1802085 := interval (by decide +kernel)
private theorem p338 : Clear 1802085 1821308 := interval (by decide +kernel)
private theorem p339 : Clear 1821308 1840531 := interval (by decide +kernel)
private theorem p340 : Clear 1840531 1859754 := interval (by decide +kernel)
private theorem p341 : Clear 1859754 1878977 := interval (by decide +kernel)
private theorem p342 : Clear 1878977 1898200 := interval (by decide +kernel)
private theorem p343 : Clear 1898200 1917423 := interval (by decide +kernel)
private theorem p344 : Clear 1917423 1936646 := interval (by decide +kernel)
private theorem p345 : Clear 1936646 1955869 := interval (by decide +kernel)
private theorem p346 : Clear 1955869 1975092 := interval (by decide +kernel)
private theorem p347 : Clear 1975092 1988177 := interval (by decide +kernel)

private theorem all_checked : Clear 1 1988177 :=
  (((((((p001.join p002).join
                (p003.join (p004.join p005))).join
              ((p006.join p007).join
                (p008.join (p009.join p010)))).join
            (((p011.join p012).join
                (p013.join (p014.join p015))).join
              ((p016.join (p017.join p018)).join
                (p019.join (p020.join p021))))).join
          ((((p022.join p023).join
                (p024.join (p025.join p026))).join
              ((p027.join (p028.join p029)).join
                (p030.join (p031.join p032)))).join
            (((p033.join p034).join
                (p035.join (p036.join p037))).join
              ((p038.join (p039.join p040)).join
                (p041.join (p042.join p043)))))).join
        (((((p044.join p045).join
                (p046.join (p047.join p048))).join
              ((p049.join p050).join
                (p051.join (p052.join p053)))).join
            (((p054.join p055).join
                (p056.join (p057.join p058))).join
              ((p059.join (p060.join p061)).join
                (p062.join (p063.join p064))))).join
          ((((p065.join p066).join
                (p067.join (p068.join p069))).join
              ((p070.join (p071.join p072)).join
                (p073.join (p074.join p075)))).join
            (((p076.join p077).join
                (p078.join (p079.join p080))).join
              ((p081.join (p082.join p083)).join
                (p084.join (p085.join p086))))))).join
      ((((((p087.join p088).join
                (p089.join (p090.join p091))).join
              ((p092.join p093).join
                (p094.join (p095.join p096)))).join
            (((p097.join p098).join
                (p099.join (p100.join p101))).join
              ((p102.join (p103.join p104)).join
                (p105.join (p106.join p107))))).join
          ((((p108.join p109).join
                (p110.join (p111.join p112))).join
              ((p113.join (p114.join p115)).join
                (p116.join (p117.join p118)))).join
            (((p119.join p120).join
                (p121.join (p122.join p123))).join
              ((p124.join (p125.join p126)).join
                (p127.join (p128.join p129)))))).join
        (((((p130.join p131).join
                (p132.join (p133.join p134))).join
              ((p135.join (p136.join p137)).join
                (p138.join (p139.join p140)))).join
            (((p141.join p142).join
                (p143.join (p144.join p145))).join
              ((p146.join (p147.join p148)).join
                (p149.join (p150.join p151))))).join
          ((((p152.join p153).join
                (p154.join (p155.join p156))).join
              ((p157.join (p158.join p159)).join
                (p160.join (p161.join p162)))).join
            (((p163.join p164).join
                (p165.join (p166.join p167))).join
              ((p168.join (p169.join p170)).join
                (p171.join (p172.join p173)))))))).join
    (((((((p174.join p175).join
                (p176.join (p177.join p178))).join
              ((p179.join p180).join
                (p181.join (p182.join p183)))).join
            (((p184.join p185).join
                (p186.join (p187.join p188))).join
              ((p189.join (p190.join p191)).join
                (p192.join (p193.join p194))))).join
          ((((p195.join p196).join
                (p197.join (p198.join p199))).join
              ((p200.join (p201.join p202)).join
                (p203.join (p204.join p205)))).join
            (((p206.join p207).join
                (p208.join (p209.join p210))).join
              ((p211.join (p212.join p213)).join
                (p214.join (p215.join p216)))))).join
        (((((p217.join p218).join
                (p219.join (p220.join p221))).join
              ((p222.join (p223.join p224)).join
                (p225.join (p226.join p227)))).join
            (((p228.join p229).join
                (p230.join (p231.join p232))).join
              ((p233.join (p234.join p235)).join
                (p236.join (p237.join p238))))).join
          ((((p239.join p240).join
                (p241.join (p242.join p243))).join
              ((p244.join (p245.join p246)).join
                (p247.join (p248.join p249)))).join
            (((p250.join p251).join
                (p252.join (p253.join p254))).join
              ((p255.join (p256.join p257)).join
                (p258.join (p259.join p260))))))).join
      ((((((p261.join p262).join
                (p263.join (p264.join p265))).join
              ((p266.join p267).join
                (p268.join (p269.join p270)))).join
            (((p271.join p272).join
                (p273.join (p274.join p275))).join
              ((p276.join (p277.join p278)).join
                (p279.join (p280.join p281))))).join
          ((((p282.join p283).join
                (p284.join (p285.join p286))).join
              ((p287.join (p288.join p289)).join
                (p290.join (p291.join p292)))).join
            (((p293.join p294).join
                (p295.join (p296.join p297))).join
              ((p298.join (p299.join p300)).join
                (p301.join (p302.join p303)))))).join
        (((((p304.join p305).join
                (p306.join (p307.join p308))).join
              ((p309.join (p310.join p311)).join
                (p312.join (p313.join p314)))).join
            (((p315.join p316).join
                (p317.join (p318.join p319))).join
              ((p320.join (p321.join p322)).join
                (p323.join (p324.join p325))))).join
          ((((p326.join p327).join
                (p328.join (p329.join p330))).join
              ((p331.join (p332.join p333)).join
                (p334.join (p335.join p336)))).join
            (((p337.join p338).join
                (p339.join (p340.join p341))).join
              ((p342.join (p343.join p344)).join
                (p345.join (p346.join p347))))))))

end Evaluation

end Squares

/-- A cubefull square through `10^27` cannot have a positive squarefull predecessor. -/
theorem squares27 {x : ℕ} (hx : 2 ≤ x) (hu : x ^ 2 ≤ 10 ^ 27) (hf : Full 3 (x ^ 2)) :
    ¬ Full 2 (x ^ 2 - 1) :=
  Squares.conclude Squares.all_checked Squares.fourth_checked hx hu hf

end Erdos366
