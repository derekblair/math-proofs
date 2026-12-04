import Mathproofs.Combinatorics.HammingBurningCaseReduction
import Mathproofs.Combinatorics.HammingBurningNumerical

namespace PackedFastFour

def sumPow (b : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => b^x + sumPow b xs

def down : List Nat → List Nat
  | [] => []
  | 0::xs => down xs
  | (x+1)::xs => x::down xs

theorem down_le (xs : List Nat) : (down xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => cases x <;> simp [down] <;> omega

theorem count_down (xs : List Nat) (k : Nat) :
    (down xs).count k = xs.count (k+1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [down, List.count_cons, ih]

theorem count_le (xs : List Nat) (k : Nat) :
    xs.count k ≤ xs.length := by
  rw [List.count_eq_length_filter]
  exact List.length_filter_le _ _

theorem sumPow_split (b : Nat) (xs : List Nat) :
    sumPow b xs = xs.count 0 + b * sumPow b (down xs) := by
  induction xs with
  | nil => simp [sumPow, down]
  | cons x xs ih =>
    cases x with
    | zero => simp [sumPow, List.count_cons, down, ih] <;> omega
    | succ x => simp [sumPow, List.count_cons, down, ih, Nat.pow_succ, Nat.mul_add] <;> ac_rfl

theorem digit_sumPow (b : Nat) (xs : List Nat) (h : xs.length < b) (k : Nat) :
    sumPow b xs / b ^ k % b = xs.count k := by
  induction k generalizing xs with
  | zero =>
    simp only [Nat.pow_zero, Nat.div_one]
    rw [sumPow_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (count_le xs 0) h)]
  | succ k ih =>
    have hp : 0 < b := by omega
    have hd : sumPow b xs / b = sumPow b (down xs) := by
      rw [sumPow_split, Nat.add_mul_div_left _ _ hp,
        Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (count_le xs 0) h), Nat.zero_add]
    rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, hd,
      ih (down xs) (Nat.lt_of_le_of_lt (down_le xs) h), count_down]

#print axioms digit_sumPow
end PackedFastFour

namespace PackedFastFour
open TernaryCover

def exponent {α : Type} (weight : α → Digit → Nat) : List α → List Digit → Nat
  | c::cs, x::xs => weight c x + exponent weight cs xs
  | _, _ => 0

def expRoster {α : Type} (weight : α → Digit → Nat) (cs : List α) : List Nat :=
  (words cs.length).map (exponent weight cs)

def factor {α : Type} (b : Nat) (weight : α → Digit → Nat) (c : α) : Nat :=
  b ^ weight c .a + b ^ weight c .b + b ^ weight c .c

def evaluate {α : Type} (b : Nat) (weight : α → Digit → Nat) (cs : List α) : Nat :=
  (cs.map (factor b weight)).prod

theorem sumPow_append (b : Nat) (xs ys : List Nat) :
    sumPow b (xs++ys) = sumPow b xs + sumPow b ys := by
  induction xs with
  | nil => simp [sumPow]
  | cons x xs ih => simp [sumPow, ih, Nat.add_assoc]

theorem sumPow_shift (b k : Nat) (xs : List Nat) :
    sumPow b (xs.map (k+·)) = b^k * sumPow b xs := by
  induction xs with
  | nil => simp [sumPow]
  | cons x xs ih => simp [sumPow, Nat.pow_add, Nat.mul_add, ih]

theorem expRoster_cons {α : Type} (weight : α → Digit → Nat) (c : α) (cs : List α) :
    expRoster weight (c::cs) =
      ((expRoster weight cs).map (weight c .a + ·)) ++
      ((expRoster weight cs).map (weight c .b + ·)) ++
      ((expRoster weight cs).map (weight c .c + ·)) := by
  simp only [expRoster, List.length_cons, words, List.map_append, List.map_map]
  rfl

theorem eval_eq_sumPow {α : Type} (b : Nat) (weight : α → Digit → Nat) (cs : List α) :
    evaluate b weight cs = sumPow b (expRoster weight cs) := by
  induction cs with
  | nil => simp [evaluate, expRoster, words, exponent, sumPow]
  | cons c cs ih =>
    rw [expRoster_cons, sumPow_append, sumPow_append, sumPow_shift, sumPow_shift, sumPow_shift, ← ih]
    simp [evaluate, factor, Nat.add_mul]

theorem words_card (n : Nat) : (words n).length = 3^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words, ih, Nat.pow_succ]; omega

theorem roster_card {α : Type} (weight : α → Digit → Nat) (cs : List α) :
    (expRoster weight cs).length = 3^cs.length := by
  simp [expRoster, words_card]

theorem digit_evaluate {α : Type} (b : Nat) (weight : α → Digit → Nat) (cs : List α)
    (h : 3^cs.length < b) (k : Nat) :
    evaluate b weight cs / b^k % b = (expRoster weight cs).count k := by
  rw [eval_eq_sumPow]
  exact digit_sumPow _ _ (by rw [roster_card]; exact h) _

#print axioms digit_evaluate
end PackedFastFour


namespace PackedFastFour
open TernaryCover

def convolve (mask : List Nat) : List Nat → List Nat
  | [] => []
  | x::xs => mask.map (x+·) ++ convolve mask xs

theorem sumPow_convolve (b : Nat) (mask xs : List Nat) :
    sumPow b (convolve mask xs) = sumPow b xs * sumPow b mask := by
  induction xs with
  | nil => simp [convolve, sumPow]
  | cons x xs ih => simp [convolve, sumPow, sumPow_append, sumPow_shift, ih, Nat.add_mul]

theorem digit_sumPow_cap (b : Nat) (xs : List Nat) (hp : 0 < b)
    (h : ∀ k, xs.count k < b) (k : Nat) :
    sumPow b xs / b ^ k % b = xs.count k := by
  induction k generalizing xs with
  | zero =>
    simp only [Nat.pow_zero, Nat.div_one]
    rw [sumPow_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h 0)]
  | succ k ih =>
    have hd : sumPow b xs / b = sumPow b (down xs) := by
      rw [sumPow_split, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (h 0), Nat.zero_add]
    rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, hd,
      ih (down xs) (fun j => by rw [count_down]; exact h _), count_down]

theorem nodup_count_le (xs : List Nat) (h : xs.Nodup) (k : Nat) :
    xs.count k ≤ 1 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp h
    by_cases he : x = k
    · subst k
      have hz : xs.count x = 0 := List.count_eq_zero.mpr h1
      simp [List.count_cons, hz]
    · simpa [List.count_cons, he] using ih h2

theorem shifted_mask_nodup (mask : List Nat) (h : mask.Nodup) (x : Nat) :
    (mask.map (x+·)).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map]
  induction h with
  | nil => exact List.Pairwise.nil
  | cons hn _ ih =>
    apply List.Pairwise.cons _ ih
    intro y hy he
    exact hn y hy (by omega)

theorem mask_count (mask : List Nat) (h : mask.Nodup) (xs : List Nat) (k : Nat) :
    (convolve mask xs).count k =
      count (fun x => (mask.map (x+·)).contains k) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hm := nodup_count_le _ (shifted_mask_nodup mask h x) k
    have hd : (mask.map (x+·)).count k = bit ((mask.map (x+·)).contains k) := by
      by_cases he : k ∈ mask.map (x+·)
      · have hh := List.count_pos_iff.mpr he
        rw [List.contains_iff_mem.mpr he]
        change (mask.map (x+·)).count k = 1
        omega
      · have hf : (mask.map (x+·)).contains k = false := by
          cases hc : (mask.map (x+·)).contains k
          · rfl
          · exact False.elim (he (List.contains_iff_mem.mp hc))
        rw [hf, List.count_eq_zero.mpr he]
        rfl
    simp only [convolve, List.count_append, count, hd, ih]

theorem ternary_count_le {α : Type} (p : α → Bool) (xs : List α) :
    count p xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih => cases hp : p x <;> simp [count, bit, hp] <;> omega

theorem masked_coefficient {α : Type} (b : Nat) (weight : α → Digit → Nat)
    (cs : List α) (h : 3^cs.length < b) (mask : List Nat) (hm : mask.Nodup) (k : Nat) :
    (evaluate b weight cs * sumPow b mask) / b^k % b =
      count (fun w => (mask.map (exponent weight cs w+·)).contains k) (words cs.length) := by
  rw [eval_eq_sumPow, ← sumPow_convolve,
    digit_sumPow_cap _ _ (Nat.zero_lt_of_lt h) (fun j => by
      rw [mask_count _ hm]
      exact Nat.lt_of_le_of_lt (ternary_count_le _ _) (by rw [roster_card]; exact h)),
    mask_count _ hm, expRoster, count_map]

#print axioms masked_coefficient
end PackedFastFour

namespace H12PackedBridge
open PackedFastFour TernaryCover HammingCover

abbrev Col := Triple × Digit

def rad (a b c d : Nat) : Nat := d + 13*c + 169*b + 2197*a

def addr (v : Vec 4) := rad (v 0) (v 1) (v 2) (v 3)

def weight (c : Col) (d : Digit) : Nat := addr (bumpFour c d)

def mask4Exp : List Nat :=
  (List.range 4).flatMap fun a => (List.range 5).flatMap fun b =>
    (List.range 6).flatMap fun c => (List.range 7).map fun d => rad a b c d

theorem mask4_nodup : mask4Exp.Nodup := by
  suffices hs : mask4Exp.Pairwise (· < ·) by exact hs.imp (fun h => Nat.ne_of_lt h)
  unfold mask4Exp
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro a ha
    apply List.pairwise_flatMap.mpr
    refine ⟨?_,?_⟩
    · intro b hb
      apply List.pairwise_flatMap.mpr
      refine ⟨?_,?_⟩
      · intro c hc
        rw [List.pairwise_map]
        exact List.pairwise_lt_range.imp (fun h => by unfold rad; omega)
      · apply List.pairwise_lt_range.imp_of_mem
        intro c C hc hC hlt x hx y hy
        simp only [List.mem_range,List.mem_map] at hc hC hx hy
        obtain ⟨d,hd,rfl⟩ := hx
        obtain ⟨D,hD,rfl⟩ := hy
        unfold rad
        omega
    · apply List.pairwise_lt_range.imp_of_mem
      intro b B hb hB hlt x hx y hy
      simp only [List.mem_range,List.mem_map,List.mem_flatMap] at hb hB hx hy
      obtain ⟨c,hc,d,hd,rfl⟩ := hx
      obtain ⟨C,hC,D,hD,rfl⟩ := hy
      unfold rad
      omega
  · apply List.pairwise_lt_range.imp_of_mem
    intro a A ha hA hlt x hx y hy
    simp only [List.mem_range,List.mem_map,List.mem_flatMap] at ha hA hx hy
    obtain ⟨b,hb,c,hc,d,hd,rfl⟩ := hx
    obtain ⟨B,hB,C,hC,D,hD,rfl⟩ := hy
    unfold rad
    omega

theorem mask4_mem (k : Nat) :
    k ∈ mask4Exp ↔ ∃ a b c d, a ≤ 3 ∧ b ≤ 4 ∧ c ≤ 5 ∧ d ≤ 6 ∧ rad a b c d = k := by
  simp only [mask4Exp, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,d,hd,he⟩
    exact ⟨a,b,c,d,by omega,by omega,by omega,by omega,he⟩
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,he⟩
    exact ⟨a,by omega,b,by omega,c,by omega,d,by omega,he⟩

theorem addr_add (v w : Vec 4) : addr (plus v w) = addr v + addr w := by
  simp only [addr, rad, plus]
  omega

theorem run_addr (cs : List Col) (w : List Digit) (s : Vec 4) :
    addr (run bumpFour s cs w) = addr s + exponent weight cs w := by
  induction cs generalizing w s with
  | nil => simp [run, exponent]
  | cons c cs ih =>
    cases w with
    | nil => simp [run, exponent]
    | cons d ds =>
      rw [run, ih, addr_add]
      simp only [exponent, weight, Nat.add_assoc]

theorem bumpFour_le_one (c : Col) (d : Digit) (i : Fin 4) : bumpFour c d i ≤ 1 := by
  rcases c with ⟨⟨a,b,c⟩,e⟩
  cases a <;> cases b <;> cases c <;> cases e <;> cases d <;>
    exact Fin.cases (by decide) (fun i => Fin.cases (by decide) (fun j =>
      Fin.cases (by decide) (fun k => Fin.cases (by decide) (fun z => Fin.elim0 z) k) j) i) i

theorem run_bound (cs : List Col) (w : List Digit) (s : Vec 4) (i : Fin 4) :
    run bumpFour s cs w i ≤ s i + cs.length := by
  induction cs generalizing w s with
  | nil => simp [run]
  | cons c cs ih =>
    cases w with
    | nil => simp [run]
    | cons d ds =>
      rw [run]
      have hi := ih ds (plus s (bumpFour c d))
      have hb := bumpFour_le_one c d i
      change s i + bumpFour c d i + cs.length ≥ _ at hi
      simp only [List.length_cons]
      omega

theorem radix_last (a A b B c C : Nat) (ha : a < 13) (hb : b ≤ c) (hc : c < 13)
    (h : a + 13*A + (b + 13*B) = c + 13*C) : a + b = c ∧ A + B = C := by
  have hmod : (a+b) % 13 = c := by
    have hh : a+b + 13*(A+B) = c + 13*C := by omega
    have hm := congrArg (· % 13) hh
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc] using hm
  have hlo : a+b < c+13 := by omega
  have hq := Nat.mod_add_div (a+b) 13
  rw [hmod] at hq
  omega

theorem mask_corner_iff (a b c d : Nat)
    (ha : a < 13) (hb : b < 13) (hc : c < 13) (hd : d < 13) :
    H12Packed.corner4 ∈ mask4Exp.map (rad a b c d + ·) ↔
      a ≤ 3 ∧ b ≤ 4 ∧ c ≤ 5 ∧ d ≤ 6 := by
  rw [List.mem_map]
  constructor
  · rintro ⟨k,hk,he⟩
    obtain ⟨A,B,C,D,hA,hB,hC,hD,hr⟩ := (mask4_mem k).mp hk
    subst k
    unfold H12Packed.corner4 rad at he
    have h0 : d + 13*(c+13*(b+13*a)) + (D + 13*(C+13*(B+13*A))) =
        6 + 13*(5+13*(4+13*3)) := by omega
    obtain ⟨hd',h1⟩ := radix_last _ _ _ _ _ _ hd hD (by decide) h0
    have h1' : c + 13*(b+13*a) + (C + 13*(B+13*A)) = 5 + 13*(4+13*3) := by omega
    obtain ⟨hc',h2⟩ := radix_last _ _ _ _ _ _ hc hC (by decide) h1'
    have h2' : b + 13*a + (B + 13*A) = 4 + 13*3 := by omega
    obtain ⟨hb',ha'⟩ := radix_last _ _ _ _ _ _ hb hB (by decide) h2'
    omega
  · rintro ⟨ha',hb',hc',hd'⟩
    refine ⟨rad (3-a) (4-b) (5-c) (6-d), (mask4_mem _).mpr ?_, ?_⟩
    · exact ⟨_,_,_,_,by omega,by omega,by omega,by omega,rfl⟩
    · unfold H12Packed.corner4 rad
      omega

#print axioms mask4_nodup
#print axioms mask_corner_iff
end H12PackedBridge

namespace H12PackedBridge
open PackedFastFour TernaryCover HammingCover

theorem foldl_sumPow (b z : Nat) (xs : List Nat) :
    (xs.map (b^·)).foldl (·+·) z = z + sumPow b xs := by
  induction xs generalizing z with
  | nil => simp [sumPow]
  | cons x xs ih => simp [sumPow, ih, Nat.add_assoc]

theorem mask4_eq : H12Packed.sumMask4 = sumPow H12Packed.base mask4Exp := by
  have h : ((List.range 4).flatMap fun a => (List.range 5).flatMap fun b =>
      (List.range 6).flatMap fun c => (List.range 7).map fun d =>
        H12Packed.mon4 a b c d) = mask4Exp.map (H12Packed.base^·) := by
    simp only [mask4Exp, List.map_flatMap, List.map_map, Function.comp_def, H12Packed.mon4, rad]
  rw [H12Packed.sumMask4,h,foldl_sumPow,Nat.zero_add]

theorem window_masks_mass (cs : List Col) (h : cs.length = 12) :
    ((evaluate H12Packed.base weight cs * H12Packed.sumMask4) % H12Packed.lim4) /
      H12Packed.base^H12Packed.corner4 = denseOutsideFour cs := by
  have hb : 3^cs.length < H12Packed.base := by rw [h]; decide
  rw [H12Packed.lim4, Nat.pow_succ, Nat.mod_mul_right_div_self, mask4_eq,
    masked_coefficient _ _ _ hb _ mask4_nodup, denseOutsideFour_counts]
  congr 1
  funext w
  let v := run bumpFour (fun _ => 0) cs w
  have hv (i : Fin 4) : v i < 13 := by
    have hh := run_bound cs w (fun _ => 0) i
    change v i ≤ 0 + cs.length at hh
    omega
  have hex : exponent weight cs w = addr v := by
    have hh := run_addr cs w (fun _ => 0)
    change addr v = 0 + exponent weight cs w at hh
    exact (Nat.zero_add _ ▸ hh).symm
  rw [hex]
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  have hh := mask_corner_iff _ _ _ _ (hv 0) (hv 1) (hv 2) (hv 3)
  change H12Packed.corner4 ∈ mask4Exp.map (addr v + ·) ↔ fits [4,5,6,7] (List.ofFn v) = true
  rw [addr, hh, fourFit_iff]
  constructor
  · rintro ⟨ha,hb,hc,hd⟩ i
    exact Fin.cases ha (fun i => Fin.cases hb (fun i => Fin.cases hc
      (fun i => Fin.cases hd (fun j => Fin.elim0 j) i) i) i) i
  · intro hh
    exact ⟨hh 0, hh 1, hh 2, hh 3⟩

#print axioms window_masks_mass
end H12PackedBridge


namespace H12PackedBridge
open PackedFastFour TernaryCover HammingCover

def digitCode : Digit → Nat | .a => 0 | .b => 1 | .c => 2

theorem factor_code (a b c d : Digit) :
    H12Packed.factor4 (digitCode a) (digitCode b) (digitCode c) (digitCode d) =
      factor H12Packed.base weight ((a,b,c),d) := by
  unfold H12Packed.factor4
  change (0 + H12Packed.mon4 (H12Packed.bitEq (digitCode a) 0)
      (H12Packed.bitEq (digitCode b) 0) (H12Packed.bitEq (digitCode c) 0)
      (H12Packed.bitEq (digitCode d) 0) + _) + _ = _
  rw [Nat.zero_add]
  have hb (x y : Digit) : H12Packed.bitEq (digitCode x) (digitCode y) = bit (decide (y = x)) := by
    cases x <;> cases y <;> rfl
  change (H12Packed.mon4 (H12Packed.bitEq (digitCode a) (digitCode .a))
      (H12Packed.bitEq (digitCode b) (digitCode .a)) (H12Packed.bitEq (digitCode c) (digitCode .a))
      (H12Packed.bitEq (digitCode d) (digitCode .a)) +
      H12Packed.mon4 (H12Packed.bitEq (digitCode a) (digitCode .b))
      (H12Packed.bitEq (digitCode b) (digitCode .b)) (H12Packed.bitEq (digitCode c) (digitCode .b))
      (H12Packed.bitEq (digitCode d) (digitCode .b)) +
      H12Packed.mon4 (H12Packed.bitEq (digitCode a) (digitCode .c))
      (H12Packed.bitEq (digitCode b) (digitCode .c)) (H12Packed.bitEq (digitCode c) (digitCode .c))
      (H12Packed.bitEq (digitCode d) (digitCode .c))) = _
  simp only [hb]
  rfl

def groupCols (t : Triple) (s : H12Packed.Split) : List Col :=
  List.replicate s.1 (t,.a) ++ List.replicate s.2.1 (t,.b) ++ List.replicate s.2.2 (t,.c)

def profileCols (s : H12Packed.Split4) : List Col :=
  groupCols (.a,.a,.b) s.1 ++ groupCols (.a,.b,.a) s.2.1 ++
    groupCols (.a,.b,.b) s.2.2.1 ++ groupCols (.a,.b,.c) s.2.2.2

theorem evaluate_append {α : Type} (b : Nat) (weight : α → Digit → Nat) (xs ys : List α) :
    evaluate b weight (xs++ys) = evaluate b weight xs * evaluate b weight ys := by
  simp [evaluate]

theorem evaluate_replicate {α : Type} (b : Nat) (weight : α → Digit → Nat) (c : α) (n : Nat) :
    evaluate b weight (List.replicate n c) = factor b weight c ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change factor b weight c * evaluate b weight (List.replicate n c) = _
    rw [ih, Nat.pow_succ, Nat.mul_comm]

theorem repeat4_mod (q n x : Nat) :
    H12Packed.repeat4 q n x % H12Packed.lim4 = (q^n*x) % H12Packed.lim4 := by
  induction n generalizing x with
  | zero => simp [H12Packed.repeat4]
  | succ n ih => rw [H12Packed.repeat4, ih, H12Packed.cut4, Nat.mul_mod_mod, Nat.pow_succ, Nat.mul_assoc]

theorem mul_mod_congr {x y x' y' m : Nat} (hx : x%m=x'%m) (hy : y%m=y'%m) :
    (x*y)%m = (x'*y')%m := by
  calc
    _ = (x%m * (y%m))%m := Nat.mul_mod _ _ _
    _ = (x'%m * (y'%m))%m := by rw [hx,hy]
    _ = _ := (Nat.mul_mod _ _ _).symm

theorem group4_mod (a b c : Digit) (s : H12Packed.Split) (x : Nat) :
    H12Packed.group4 (digitCode a) (digitCode b) (digitCode c) s x % H12Packed.lim4 =
      (evaluate H12Packed.base weight (groupCols (a,b,c) s) * x) % H12Packed.lim4 := by
  rcases s with ⟨p,q,r⟩
  unfold H12Packed.group4 groupCols
  simp only [evaluate_append, evaluate_replicate, factor_code, Prod.fst, Prod.snd]
  have h0 := factor_code a b c .a
  have h1 := factor_code a b c .b
  have h2 := factor_code a b c .c
  change H12Packed.factor4 _ _ _ 0 = _ at h0
  change H12Packed.factor4 _ _ _ 1 = _ at h1
  change H12Packed.factor4 _ _ _ 2 = _ at h2
  rw [h0,h1,h2,repeat4_mod]
  have hq := repeat4_mod (factor H12Packed.base weight ((a,b,c),.b)) q
      (H12Packed.repeat4 (factor H12Packed.base weight ((a,b,c),.a)) p x)
  have hp := repeat4_mod (factor H12Packed.base weight ((a,b,c),.a)) p x
  rw [mul_mod_congr rfl hq]
  rw [mul_mod_congr rfl (mul_mod_congr rfl hp)]
  apply congrArg (· % H12Packed.lim4)
  ac_rfl

theorem profile4_mass (s : H12Packed.Split4) (h : (profileCols s).length = 12) :
    H12Packed.profile4 s = denseOutsideFour (profileCols s) := by
  rw [← window_masks_mass _ h]
  rcases s with ⟨u,v,w,z⟩
  unfold H12Packed.profile4 H12Packed.cut4 profileCols
  simp only [evaluate_append, Prod.fst, Prod.snd]
  apply congrArg (fun n => n / H12Packed.base ^ H12Packed.corner4)
  rw [Nat.mul_comm (H12Packed.sumMask4)]
  apply mul_mod_congr _ rfl
  -- Repeated truncated multiplication is exactly the untruncated product mod lim4.
  let U := H12Packed.group4 (digitCode .a) (digitCode .a) (digitCode .b) u 1
  let V := H12Packed.group4 (digitCode .a) (digitCode .b) (digitCode .a) v U
  let W := H12Packed.group4 (digitCode .a) (digitCode .b) (digitCode .b) w V
  have hu : U % H12Packed.lim4 = _ := group4_mod .a .a .b u 1
  have hv : V % H12Packed.lim4 = _ := group4_mod .a .b .a v U
  have hw : W % H12Packed.lim4 = _ := group4_mod .a .b .b w V
  have hz := group4_mod .a .b .c z W
  change H12Packed.group4 (digitCode .a) (digitCode .b) (digitCode .c) z W %
    H12Packed.lim4 = _
  rw [hz, mul_mod_congr rfl hw, mul_mod_congr rfl (mul_mod_congr rfl hv),
    mul_mod_congr rfl (mul_mod_congr rfl (mul_mod_congr rfl hu))]
  simp only [Nat.mul_one]
  apply congrArg (· % H12Packed.lim4)
  ac_rfl

#print axioms profile4_mass
end H12PackedBridge


namespace H12Packed

theorem mem_splits_of_sum {a b c n : Nat} (h : a + b + c = n) :
    (a,b,c) ∈ splits n := by
  unfold splits
  apply List.mem_flatMap.mpr
  refine ⟨a, List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
  refine ⟨b, List.mem_range.mpr (by omega), ?_⟩
  have hc : n - a - b = c := by omega
  simp [hc]

end H12Packed

namespace TernaryCover
open H12Packed

abbrev QuadKind := TripleKind × Digit

def fourthCounts (xs : List QuadKind) (k : TripleKind) : Split :=
  (xs.count (k,.a), xs.count (k,.b), xs.count (k,.c))

def fourthHistogram (xs : List QuadKind) : Split4 :=
  (fourthCounts xs .aab, fourthCounts xs .aba, fourthCounts xs .abb, fourthCounts xs .abc)

def quadBlock (k : TripleKind) (s : Split) : List QuadKind :=
  List.replicate s.1 (k,.a) ++ List.replicate s.2.1 (k,.b) ++ List.replicate s.2.2 (k,.c)

def quadBlocks (s : Split4) : List QuadKind :=
  quadBlock .aab s.1 ++ quadBlock .aba s.2.1 ++
    quadBlock .abb s.2.2.1 ++ quadBlock .abc s.2.2.2

theorem fourthCounts_sum (xs : List QuadKind) (k : TripleKind) :
    (fourthCounts xs k).1 + (fourthCounts xs k).2.1 + (fourthCounts xs k).2.2 =
      (xs.map Prod.fst).count k := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨j,d⟩
    cases k <;> cases j <;> cases d <;>
      simp [fourthCounts, List.count_cons] at ih ⊢ <;> omega

theorem fourthHistogram_mem (xs : List QuadKind) :
    fourthHistogram xs ∈ split4s (kindMultiplicity (xs.map Prod.fst)) := by
  unfold split4s kindMultiplicity fourthHistogram
  apply List.mem_flatMap.mpr
  refine ⟨fourthCounts xs .aab, ?_, List.mem_flatMap.mpr ?_⟩
  · exact mem_splits_of_sum (fourthCounts_sum xs .aab)
  refine ⟨fourthCounts xs .aba, ?_, List.mem_flatMap.mpr ?_⟩
  · exact mem_splits_of_sum (fourthCounts_sum xs .aba)
  refine ⟨fourthCounts xs .abb, ?_, List.mem_map.mpr ?_⟩
  · exact mem_splits_of_sum (fourthCounts_sum xs .abb)
  exact ⟨fourthCounts xs .abc, mem_splits_of_sum (fourthCounts_sum xs .abc), rfl⟩

theorem quadKinds_perm_blocks (xs : List QuadKind)
    (h : (xs.map Prod.fst).count .aaa = 0) :
    xs.Perm (quadBlocks (fourthHistogram xs)) := by
  apply List.perm_iff_count.mpr
  intro x
  rcases x with ⟨k,d⟩
  cases k <;> cases d
  all_goals simp [quadBlocks, quadBlock, fourthHistogram, fourthCounts,
    List.count_append, List.count_replicate]
  all_goals have hh := fourthCounts_sum xs .aaa
            simp only [fourthCounts] at hh
            omega

theorem firstKind_map_quadKind (cols : List QuadColumn) :
    (cols.map quadKind).map Prod.fst = (cols.map Prod.fst).map tripleKind := by
  simp [List.map_map, Function.comp_def, quadKind]

theorem normalized_quad_survivor (accept : Vec 4 → Bool) (cols : List QuadColumn)
    (v : Vec 4) (hp : kindMultiplicity ((cols.map Prod.fst).map tripleKind) ∈ fourthProfiles) :
    ∃ s ∈ split4s (kindMultiplicity ((cols.map Prod.fst).map tripleKind)),
      mass bump4 accept cols v =
        mass (fun k => bump4 (quadRepresentative k)) accept (quadBlocks s) v := by
  have ha : ∀ p ∈ fourthProfiles, p.1 = 0 := by decide
  have hzero : ((cols.map quadKind).map Prod.fst).count .aaa = 0 := by
    rw [firstKind_map_quadKind]
    exact ha _ hp
  refine ⟨fourthHistogram (cols.map quadKind), ?_, ?_⟩
  · rw [← firstKind_map_quadKind]
    exact fourthHistogram_mem _
  · rw [normalize_quad_columns]
    exact mass_perm _ _ (quadKinds_perm_blocks _ hzero) v

end TernaryCover

#print axioms TernaryCover.normalized_quad_survivor
namespace TernaryCover

/-- Ternary ball mass, with the center length as its first argument. -/
def ternaryBallMass : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, 0 => ternaryBallMass n 0
  | n+1, r+1 => ternaryBallMass n (r+1) + 2 * ternaryBallMass n r

def inHammingBall (center : List Digit) (r : Nat) (word : List Digit) : Bool :=
  decide (hamming center word ≤ r)

/-- Separating off the first symbol finds one match and two mismatches. -/
theorem count_hamming_ball (center : List Digit) (r : Nat) :
    count (inHammingBall center r) (words center.length) =
      ternaryBallMass center.length r := by
  induction center generalizing r with
  | nil =>
      simp [inHammingBall, words, count, hamming, bit, ternaryBallMass]
  | cons d ds ih =>
      change (∀ r : Nat, count (fun w => decide (hamming ds w ≤ r)) (words ds.length) = ternaryBallMass ds.length r) at ih
      cases r with
      | zero =>
          cases d <;>
            simp [count_words_succ, ternaryBallMass, inHammingBall, sum3,
              hamming, bit, Nat.one_add, count_false, ih] <;>
            simpa using ih 0
      | succ r =>
          cases d <;>
            simp [count_words_succ, ternaryBallMass, inHammingBall, sum3,
              hamming, bit, Nat.one_add, Nat.succ_le_succ_iff, ih] <;> omega


theorem count_hamming_ball_12 (center : List Digit) (hc : center.length = 12) (r : Nat) :
    count (inHammingBall center r) (words 12) = ternaryBallMass 12 r := by
  simpa only [hc] using count_hamming_ball center r

theorem ternaryBallMass12_radii :
    ([0,1,2,3,4,5] : List Nat).map (ternaryBallMass 12) =
      [1,25,289,2049,9969,35313] := by decide

theorem radius012345_capacity12
    (c0 c1 c2 c3 c4 c5 : List Digit)
    (h0 : c0.length = 12) (h1 : c1.length = 12) (h2 : c2.length = 12)
    (h3 : c3.length = 12) (h4 : c4.length = 12) (h5 : c5.length = 12) :
    capacities (words 12)
      [inHammingBall c5 5, inHammingBall c4 4, inHammingBall c3 3,
       inHammingBall c2 2, inHammingBall c1 1, inHammingBall c0 0] = 47646 := by
  simp only [capacities, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    count_hamming_ball_12 c0 h0, count_hamming_ball_12 c1 h1, count_hamming_ball_12 c2 h2,
    count_hamming_ball_12 c3 h3, count_hamming_ball_12 c4 h4, count_hamming_ball_12 c5 h5]
  decide

theorem radius01234_capacity12
    (c0 c1 c2 c3 c4 : List Digit)
    (h0 : c0.length = 12) (h1 : c1.length = 12) (h2 : c2.length = 12)
    (h3 : c3.length = 12) (h4 : c4.length = 12) :
    capacities (words 12)
      [inHammingBall c4 4, inHammingBall c3 3, inHammingBall c2 2,
       inHammingBall c1 1, inHammingBall c0 0] = 12333 := by
  simp only [capacities, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    count_hamming_ball_12 c0 h0, count_hamming_ball_12 c1 h1, count_hamming_ball_12 c2 h2,
    count_hamming_ball_12 c3 h3, count_hamming_ball_12 c4 h4]
  decide

#print axioms count_hamming_ball
#print axioms ternaryBallMass12_radii
#print axioms radius012345_capacity12
#print axioms radius01234_capacity12
end TernaryCover
