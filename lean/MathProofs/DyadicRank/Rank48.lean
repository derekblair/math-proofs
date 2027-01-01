import MathProofs.DyadicRank.SevenWords

/-! The 4×4 decomposition of Dumas, Pernet and Sedoglavic, arXiv:2506.13242,
Section 5. Row-major coefficients from PLinOpt data/4x4x4_48_rational_{L,R,P}.sms.
Scale L by 2, transpose P and scale by 8. Store low digit first in bases
8, 4 and 32 with biases 2, 1 and 8. The kernel checks a packed integer
identity. Uniqueness of bounded signed digits checks every coefficient. -/
namespace DyadicRank.Rank48
open Finset
abbrev Ix := Fin 4 × Fin 4
def pos (a : Ix) := 4*a.1.val+a.2.val

def left (r : ℕ) (a : Ix) : ℤ :=
  (((0x68a69a68a28a4944944904908001241241248241008248244d14d34534d34934914934930928920928929209209209204a04844a448049a48a49a49a68a69a29a69a48a49a49a49a9049049049048121124a44a48121129120121001001008240a24108825144824a24824a28928928928929209209200044a04849129124a24a24a24a20209049049041121124804a49049040209046926922926928825148825145124124125129049040200204140825108a20040049209204a04a04a44a41008241008244534514534d34124125125124d24d24524d25108a25108a28001241248004914934934934a04a09120128001248001246926926922928241001008241241248001241121120120124d24d24d2452490494494490920004920920 : ℕ) >>> (3*(16*r+pos a))) % 8 : ℕ) - (2 : ℤ)

def right (r : ℕ) (a : Ix) : ℤ :=
  (((0x565559555555464601a955555654555555a955065556555616165555554155695555991656555455a955a455a955a95555695569aa00a8a8999455555555595920028a02555594166941555555555951aaaaa80255556969a9a9555502a80a0a5555a406a455a455022aa82a99995555465564558aa88a02465546555555464155945516555455596446555555a45506022a028011559955550155a9a8a8a00a5516551651555955995599555555a4a446695555555955595555119956565555 : ℕ) >>> (2*(16*r+pos a))) % 4 : ℕ) - (1 : ℤ)

def post (r : ℕ) (a : Ix) : ℤ :=
  (((0x6308c2318c6308c610846210c6210c4210842108421084210852108521084210842108428ca428ca6308c6118c211846118c821104210882110421086208822188421084210842108520ca42108520ca51908329085290c31904421084411042108401002318c6308c610846308c40100421084411042108429084210842908421084a4e939d2749d2749d2731988528885190832908428ca428ca421084210849d084a5083a50839d0842108421084310c4110442108421082218822188421084210832146520ca3a52749ce94a4e94a4e94310c4310c42108421084190842908421084210849d2749d274a4e939d27421084210842908419088200842108022084210839d083a50839d083a50841188430884210842108421084190842108429084a4ca3a50839d4649d083214642108520ca421085290c5290c519085190842108428ca42108428ca6118c6308c6118c2118442108421084118841188421084400842108440083a5084a4ca3a5084a4ca42108521084210832108421088211042108821104a4e94a4e93a52749ce952108421085210842108421088200842108022084194642108428ca4210852108521084210842108329083290852888528884020842108402084210842108421086210c22104520ca321464210842108 : ℕ) >>> (5*(16*r+pos a))) % 32 : ℕ) - (8 : ℤ)

def total (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => total f n + f n

def four (f : Fin 4 → ℤ) := f 0 + f 1 + f 2 + f 3
def pack (d : ℕ) (f : Ix → ℤ) :=
  four fun i => four fun j => f (i,j) * ((16384^(d*pos (i,j)) : ℕ) : ℤ)

def power (a b c : Ix) := 256*pos a + 16*pos b + pos c

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem packed :
    total (fun r => pack 256 (left r) * pack 16 (right r) * pack 1 (post r)) 48 =
    four fun i => four fun j => four fun k =>
      16 * ((16384^power (i,k) (k,j) (i,j) : ℕ) : ℤ) := by
  decide +kernel

theorem total_eq (f : ℕ → ℤ) (n : ℕ) : total f n = ∑ i ∈ range n, f i := by
  induction n <;> simp_all [total,sum_range_succ]

theorem four_eq (f : Fin 4 → ℤ) : four f = ∑ i, f i := by
  simp [four,Fin.sum_univ_succ,add_assoc]

theorem pack_eq (d : ℕ) (f : Ix → ℤ) :
    pack d f = ∑ a, f a * (16384:ℤ)^(d*pos a) := by
  simp [pack,four_eq,Fintype.sum_prod_type]

theorem unique {α : Type} [Fintype α] (e : α → ℕ) (he : Function.Injective e)
    (f : α → ℤ) (hf : ∀ a, |f a| < 16384)
    (hs : ∑ a, f a * (16384:ℤ)^e a = 0) (a : α) : f a = 0 := by
  classical
  by_contra ha
  let t := univ.filter fun x => f x ≠ 0
  obtain ⟨x,hx,hmin⟩ := exists_min_image t e ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  have hd : (16384:ℤ)^(e x+1) ∣ ∑ y ∈ univ.erase x, f y * (16384:ℤ)^e y := by
    apply dvd_sum
    intro y hy
    by_cases h : f y = 0
    · simp [h]
    have hle := hmin y (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hn := mt (@he y x) (mem_erase.mp hy).1
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  rw [← add_sum_erase _ _ (mem_univ x)] at hs
  rw [eq_neg_of_add_eq_zero_right hs,dvd_neg,pow_succ,mul_comm (f x)] at hd
  have h := (mul_dvd_mul_iff_left (by positivity : (16384:ℤ)^e x ≠ 0)).mp hd
  have hdv : (16384:ℤ) ∣ |f x| := by
    rcases le_total 0 (f x) with h1|h1
    · rwa [abs_of_nonneg h1]
    · rwa [abs_of_nonpos h1,dvd_neg]
  have hu := Int.le_of_dvd (abs_pos.mpr (mem_filter.mp hx).2) hdv
  exact (not_lt.mpr hu) (hf x)

def coeff (a b c : Ix) := ∑ r ∈ range 48, left r a * right r b * post r c
def target (a b c : Ix) : ℤ :=
  if a.1 = c.1 ∧ a.2 = b.1 ∧ b.2 = c.2 then 16 else 0

theorem small (a b c : Ix) : |coeff a b c - target a b c| < 16384 := by
  have h : |coeff a b c| ≤ ∑ _r ∈ range 48, (230:ℤ) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro r _
    rw [abs_mul,abs_mul]
    have hl : |left r a| ≤ 5 := by unfold left; rw [abs_le]; omega
    have hr : |right r b| ≤ 2 := by unfold right; rw [abs_le]; omega
    have hp : |post r c| ≤ 23 := by unfold post; rw [abs_le]; omega
    exact mul_le_mul (mul_le_mul hl hr (by positivity) (by decide)) hp (by positivity) (by decide)
  norm_num at h
  rw [abs_le] at h
  unfold target
  rw [abs_lt]
  split <;> omega

theorem expand (r : ℕ) :
    pack 256 (left r) * pack 16 (right r) * pack 1 (post r) =
      ∑ a, ∑ b, ∑ c, left r a * right r b * post r c * (16384:ℤ)^power a b c := by
  rw [pack_eq,pack_eq,pack_eq,sum_mul,sum_mul]
  apply sum_congr rfl; intro a _
  conv => lhs; lhs; rw [mul_sum]
  rw [sum_mul]
  apply sum_congr rfl; intro b _
  rw [mul_sum]
  apply sum_congr rfl; intro c _
  simp only [power,pow_add,one_mul]
  ring

theorem collapse {R : Type} [AddCommMonoid R] (f : Ix → Ix → Ix → R) :
    (∑ a, ∑ b, ∑ c, if a.1 = c.1 ∧ a.2 = b.1 ∧ b.2 = c.2 then f a b c else 0) =
      ∑ i, ∑ j, ∑ k, f (i,k) (k,j) (i,j) := by
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl; intro i _
  rw [sum_comm (f := fun j k => f (i,k) (k,j) (i,j))]
  simp [ite_and,Finset.sum_ite_irrel]

theorem tensor (a b c : Ix) : coeff a b c = target a b c := by
  let e : Ix × Ix × Ix → ℕ := fun t => power t.1 t.2.1 t.2.2
  have he : Function.Injective e := by
    rintro ⟨⟨i,j⟩,⟨k,l⟩,m,n⟩ ⟨⟨u,v⟩,⟨w,x⟩,y,z⟩ h
    simp only [e,power,pos] at h
    simp only [Prod.mk.injEq,Fin.ext_iff]
    omega
  apply sub_eq_zero.mp
  refine unique e he (fun t => coeff t.1 t.2.1 t.2.2 - target t.1 t.2.1 t.2.2)
    (fun _ => small _ _ _) ?_ (a,b,c)
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type (α₁ := Ix) (α₂ := Ix),e,sub_mul,sum_sub_distrib,coeff,sum_mul]
  apply sub_eq_zero.mpr
  simp only [target,ite_mul,zero_mul]
  rw [collapse (fun a b c => 16 * (16384:ℤ)^power a b c)]
  have h := packed
  simp only [total_eq,expand,four_eq,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [← h]
  symm
  rw [sum_comm]
  apply sum_congr rfl; intro u _
  rw [sum_comm]
  apply sum_congr rfl; intro v _
  exact sum_comm

variable {p b : ℕ} [Fact p.Prime]

theorem contract (hp : (16:ZMod p) ≠ 0) (x y : Ix → ZMod p) (i j : Fin 4) :
    (∑ r ∈ range 48, ((post r (i,j) : ZMod p) / 16) *
      ((∑ a, (left r a : ZMod p) * x a) * (∑ d, (right r d : ZMod p) * y d))) =
      ∑ k, x (i,k) * y (k,j) := by
  have h (r : ℕ) :
      ((post r (i,j) : ZMod p) / 16) *
      ((∑ a, (left r a : ZMod p) * x a) * (∑ d, (right r d : ZMod p) * y d)) =
      ∑ a, ∑ d, ((left r a * right r d * post r (i,j) : ℤ) : ZMod p) * (x a * y d / 16) := by
    rw [sum_mul,mul_sum]
    apply sum_congr rfl; intro a _
    rw [mul_sum,mul_sum]
    apply sum_congr rfl; intro d _
    push_cast
    ring
  simp_rw [h]
  rw [sum_comm]
  have ht (a : Ix) :
      (∑ r ∈ range 48, ∑ d, ((left r a * right r d * post r (i,j) : ℤ) : ZMod p) *
        (x a * y d / 16)) =
      ∑ d, if a.1 = i ∧ a.2 = d.1 ∧ d.2 = j then x a * y d else 0 := by
    rw [sum_comm]
    apply sum_congr rfl; intro d _
    rw [← sum_mul,← Int.cast_sum,← coeff,tensor,target]
    split <;> simp
    field_simp
  simp_rw [ht]
  simp [Fintype.sum_prod_type,ite_and,sum_ite_irrel]

open SevenProduct SevenWords Matrix

def dot {α : Type} (b p : ℕ) (c v : α → ℕ) : List α → ℕ
  | [] => 0
  | a::l => (Bits.plus b p (Bits.times b p (c a) b (v a)).1 (dot b p c v l)).1

theorem dot_ok {α : Type} (hp : p ≤ 2^b) (c v : α → ZMod p) (l : List α) :
    dot b p (fun a => (c a).val) (fun a => (v a).val) l =
      (l.map fun a => c a * v a).sum.val := by
  induction l with
  | nil => simp [dot]
  | cons a l ih => simp only [dot,ih,Bits.times_spec b hp,Bits.plus_spec b hp,List.map_cons,List.sum_cons]

def keys := (List.finRange 4).product (List.finRange 4)

theorem keys_sum (f : Ix → ZMod p) : (keys.map f).sum = ∑ a, f a := by
  rw [Fintype.sum_prod_type]
  simp [keys,List.product,Fin.sum_univ_succ,List.finRange_succ,add_assoc]

structure Tables where
  L : ℕ → Ix → ℕ
  R : ℕ → Ix → ℕ
  P : ℕ → Ix → ℕ

noncomputable def tables (p : ℕ) [Fact p.Prime] : Tables where
  L r a := (left r a : ZMod p).val
  R r a := (right r a : ZMod p).val
  P r c := ((post r c : ZMod p) / 16).val

abbrev Grid (K : Type) (n : ℕ) := Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) K
variable {n : ℕ}

def mix (b p : ℕ) (c : Ix → ℕ) (W : Grid ℕ n) : Sq ℕ n :=
  of fun u v => dot b p c (fun a => W (a.1,u) (a.2,v)) keys

noncomputable def linear (c : Ix → ℤ) (W : Grid (ZMod p) n) : Sq (ZMod p) n :=
  of fun u v => ∑ a, (c a : ZMod p) * W (a.1,u) (a.2,v)

theorem mix_ok (hp : p ≤ 2^b) (c : Ix → ℤ) (W : Grid (ZMod p) n) :
    mix b p (fun a => (c a : ZMod p).val) (words W) = words (linear c W) := by
  ext u v
  exact (dot_ok hp (fun a => (c a : ZMod p)) (fun a => W (a.1,u) (a.2,v)) keys).trans
    (congrArg ZMod.val (keys_sum _))

def step (b p : ℕ) (T : Tables) (f : Sq ℕ n → Sq ℕ n → Sq ℕ n)
    (A B : Grid ℕ n) : Grid ℕ n :=
  let prods := fun r => f (mix b p (T.L r) A) (mix b p (T.R r) B)
  of fun i j => dot b p (fun r => T.P r (i.1,j.1)) (fun r => prods r i.2 j.2) (List.range 48)

set_option maxHeartbeats 800000 in
theorem step_ok (hp : p ≤ 2^b) (hn : (16:ZMod p) ≠ 0)
    (f : Sq ℕ n → Sq ℕ n → Sq ℕ n)
    (hf : ∀ A B : Sq (ZMod p) n, f (words A) (words B) = words (A*B))
    (A B : Grid (ZMod p) n) :
    step b p (tables p) f (words A) (words B) = words (A*B) := by
  ext ⟨i,u⟩ ⟨j,v⟩
  simp only [step,tables,of_apply,mix_ok hp,hf]
  let z := fun r => (linear (left r) A * linear (right r) B) u v
  refine (dot_ok hp (fun r => (post r (i,j) : ZMod p) / 16) z (List.range 48)).trans ?_
  apply congrArg ZMod.val
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Matrix.mul_apply,
    Fintype.sum_prod_type]
  simp only [z,Matrix.mul_apply,mul_sum]
  simp only [linear,of_apply]
  rw [sum_comm,sum_comm (s := (univ : Finset (Fin 4)))]
  apply sum_congr rfl; intro w _
  exact contract hn (fun a => A (a.1,u) (a.2,w)) (fun d => B (d.1,w) (d.2,v)) i j

def splitIndex (m : ℕ) : Fin 4 × Fin (4^m) ≃ Fin (4^(m+1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' 4 m).symm)

def run (b p : ℕ) (T : Tables) : (m : ℕ) → Sq ℕ (4^m) → Sq ℕ (4^m) → Sq ℕ (4^m)
  | 0, A, B => of fun _ _ => (Bits.times b p (A 0 0) b (B 0 0)).1
  | m+1, A, B =>
    let e := splitIndex m
    (step b p T (run b p T m) (A.submatrix e e) (B.submatrix e e)).submatrix e.symm e.symm

theorem run_ok (hp : p ≤ 2^b) (hn : (16:ZMod p) ≠ 0) (m : ℕ)
    (A B : Sq (ZMod p) (4^m)) :
    run b p (tables p) m (words A) (words B) = words (A*B) := by
  induction m with
  | zero =>
    ext i j
    fin_cases i; fin_cases j
    simp [run,words,Bits.times_spec b hp,Matrix.mul_apply]
  | succ m ih =>
    let e := splitIndex m
    rw [run]
    change (step b p _ _ (words (A.submatrix e e)) (words (B.submatrix e e))).submatrix
      e.symm e.symm = _
    rw [step_ok hp hn _ ih,submatrix_mul_equiv]
    ext i j
    simp [words]

/-- Static columns with all 48 child results shared and coefficient words supplied. -/
def budget (b : ℕ) : ℕ → ℕ
  | 0 => Bits.productCost b
  | m+1 => 48*budget b m + (2*48*16+16*48)*(4^m)^2*price b

theorem budget_exact (b m : ℕ) :
    budget b m + 72*16^m*price b = 48^m*(Bits.productCost b + 72*price b) := by
  induction m with
  | zero => simp [budget]
  | succ m ih =>
    rw [budget,← pow_mul,mul_comm m 2,pow_mul,show (4:ℕ)^2 = 16 by decide,
      pow_succ (16:ℕ),pow_succ (48:ℕ)]
    linear_combination 48*ih

def square (b p : ℕ) (T : Tables) (A B : Sq ℕ n) :=
  let m := Nat.clog 4 n
  let i := Fin.castLE (Nat.le_pow_clog (show 1 < 4 by decide) n)
  (run b p T m (padded (4^m) A) (padded (4^m) B)).submatrix i i

theorem square_ok (hp : p ≤ 2^b) (hn : (16:ZMod p) ≠ 0) (A B : Sq (ZMod p) n) :
    square b p (tables p) (words A) (words B) = words (A*B) := by
  simp only [square,padded_ok,run_ok hp hn]
  exact congrArg words (crop_mul (Nat.le_pow_clog (by decide) n) A B)

open TileGrid
variable {a c d : ℕ}

theorem read (ha : 0 < a) (hc : 0 < c) (A : Matrix (Fin a) (Fin d) (ZMod p))
    (B : Matrix (Fin d) (Fin c) (ZMod p)) (C : Matrix (Fin a) (Fin c) (ZMod p))
    (hp : p ≤ 2^b) (hn : (16:ZMod p) ≠ 0) (hd : 0 < d) (i : Fin a) (j : Fin c) :
    tile ha hc b p (square b p (tables p)) (words A) (words B) (words C)
      (block hd i) (block hd j) (lane hd i) (lane hd j) = ((A*B+C) i j).val :=
  read_tile ha hc A B C hp hd _ (square_ok hp hn) i j

theorem grid_le {w : ℝ} (hw : 0 ≤ w) (h48 : 48 ≤ (4:ℝ)^w) (hd : 0 < d) :
    (gridColumns a c d b (budget b (Nat.clog 4 d)) : ℝ) ≤
      TileController.price w (a,c,d)*(73*4^w*price b) := by
  apply grid_bound hd
  let m := Nat.clog 4 d
  have hs : d^2 ≤ 16^m := by
    calc
      _ ≤ (4^m)^2 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) d) _
      _ = _ := by rw [← pow_mul, mul_comm m, pow_mul, show (4:ℕ)^2 = 16 by decide]
  have hu : (4:ℝ)^m ≤ 4*d := by
    suffices (4:ℕ)^m ≤ 4*d by exact_mod_cast this
    unfold m
    rcases Nat.eq_or_lt_of_le (show 1 ≤ d from hd) with rfl | h
    · simp
    · have h₁ := Nat.pow_pred_clog_lt_self (by decide : 1 < 4) h
      have h₂ := Nat.clog_pos (by decide : 1 < 4) h
      rw [← Nat.succ_pred_eq_of_pos h₂,pow_succ]
      omega
  have hc : budget b m + d^2*(2*(b+1)) ≤ 48^m*(73*price b) := by
    have ht := Nat.mul_le_mul hs (show 2*(b+1) ≤ price b by unfold price; omega)
    have hv := Nat.mul_le_mul_left (48^m) (show Bits.productCost b ≤ price b by unfold price; omega)
    nlinarith [budget_exact b m]
  calc
    _ ≤ (48:ℝ)^m*(73*price b) := by exact_mod_cast hc
    _ ≤ ((4:ℝ)^w)^m*(73*price b) := by gcongr
    _ = ((4:ℝ)^m)^w*(73*price b) := by
      rw [← Real.rpow_mul_natCast (by norm_num), mul_comm w, Real.rpow_natCast_mul (by norm_num)]
    _ ≤ (4*(d:ℝ))^w*(73*price b) := by gcongr
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity)]; ring

/-- Binary dot products lift without wraparound at a supplied larger prime.
Taking the low bit is wiring in the arithmetic-column model. -/
def binary (b q : ℕ) (T : Tables) (A B : Sq ℕ n) :=
  (square b q T A B).map fun x => x % 2

theorem binary_ok (hp : p ≤ 2^b) (hn : (16:ZMod p) ≠ 0) (hl : n < p)
    (A B : Sq (ZMod 2) n) :
    binary b p (tables p) (words A) (words B) = words (A*B) := by
  let lift := fun X : Sq (ZMod 2) n => (words X).map (Nat.cast : ℕ → ZMod p)
  have he (X : Sq (ZMod 2) n) : words X = words (lift X) := by
    ext i j
    have h : (X i j).val < p := (X i j).val_lt.trans_le (Fact.out : Nat.Prime p).two_le
    simp only [lift,words,map_apply,ZMod.val_natCast,Nat.mod_eq_of_lt h]
  rw [binary,he A,he B,square_ok hp hn]
  ext i j
  let s := ∑ k, (A i k).val * (B k j).val
  have hs : s < p := by
    apply lt_of_le_of_lt _ hl
    calc
      _ ≤ ∑ _k : Fin n, (1:ℕ) := by
        apply sum_le_sum
        intro k _
        exact Nat.mul_le_mul (Nat.le_of_lt_succ (A i k).val_lt) (Nat.le_of_lt_succ (B k j).val_lt)
      _ = n := by simp
  have hq : (lift A * lift B) i j = (s : ZMod p) := by
    simp [s,lift,words,Matrix.mul_apply]
  have ht : (A * B) i j = (s : ZMod 2) := by
    simp [s,Matrix.mul_apply]
  simp only [words,map_apply,hq,ht,ZMod.val_natCast,Nat.mod_eq_of_lt hs]

theorem read_binary (ha : 0 < a) (hc : 0 < c) (A : Matrix (Fin a) (Fin d) (ZMod 2))
    (B : Matrix (Fin d) (Fin c) (ZMod 2)) (C : Matrix (Fin a) (Fin c) (ZMod 2))
    (hp : p ≤ 2^b) (hn : (16:ZMod p) ≠ 0) (hl : d < p) (hd : 0 < d)
    (i : Fin a) (j : Fin c) :
    tile ha hc b 2 (binary b p (tables p)) (words A) (words B) (words C)
      (block hd i) (block hd j) (lane hd i) (lane hd j) = ((A*B+C) i j).val :=
  read_tile ha hc A B C ((Fact.out : Nat.Prime p).two_le.trans hp) hd _ (binary_ok hp hn hl) i j

theorem exponent : 48 ≤ (4:ℝ)^(14/5:ℝ) ∧ (2:ℝ)^(14/5:ℝ) < 7 := by
  have h (x : ℝ) (hx : 0 ≤ x) : (x^(14/5:ℝ))^5 = x^14 := by
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  constructor
  · by_contra! he
    have ht := pow_lt_pow_left₀ he (by positivity) (by decide : (5:ℕ) ≠ 0)
    rw [h 4 (by norm_num)] at ht
    norm_num at ht
  · by_contra! he
    have ht := pow_le_pow_left₀ (by norm_num) he 5
    rw [h 2 (by norm_num)] at ht
    norm_num at ht

end DyadicRank.Rank48
