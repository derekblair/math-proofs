import MathProofs.Erdos366.Full

/-!
# Kernel test for a square or a cube

Each mask stores the possible power residues modulo a small integer.
The kernel checks every input residue. A surviving value must still
pass an exact binary search for its root.
-/

namespace Erdos366

private def residue (m mask q : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight mask (Nat.mod q m)) 1) 1

private def checkMask (k m mask : ℕ) : ℕ → ℕ → Bool
  | 0, a => residue m mask (Nat.pow a k)
  | d + 1, a =>
    checkMask k m mask d a && checkMask k m mask d (Nat.add a (Nat.pow 2 d))

private theorem checkMask_spec {k m mask d a x : ℕ} (h : checkMask k m mask d a = true)
    (hlo : a ≤ x) (hhi : x < a + 2 ^ d) : residue m mask (x ^ k) = true := by
  induction d generalizing a with
  | zero =>
    rw [pow_zero] at hhi
    have he : x = a := by omega
    subst x
    exact h
  | succ d ih =>
    rw [checkMask, Bool.and_eq_true, Nat.add_eq, Nat.pow_eq] at h
    rw [pow_succ] at hhi
    by_cases hmid : x < a + 2 ^ d
    · exact ih h.1 hlo hmid
    · exact ih h.2 (by omega) (by omega)

private theorem residue_of_check {k m mask d : ℕ} (hm : 0 < m) (hd : m ≤ 2 ^ d)
    (h : checkMask k m mask d 0 = true) (x : ℕ) : residue m mask (x ^ k) = true := by
  have hr := checkMask_spec (x := x % m) h (Nat.zero_le _) (by
    rw [zero_add]
    exact (Nat.mod_lt x hm).trans_le hd)
  unfold residue at hr ⊢
  change Nat.beq (Nat.land (Nat.shiftRight mask (x ^ k % m)) 1) 1 = true
  rw [Nat.pow_mod]
  exact hr

-- Bit i of a mask is set for each i = a^k mod m with 0 ≤ a < m.
-- For squares we use m = 16·3·5·7, 11·13·17, 19·23.
-- For cubes we use m = 9·7·13, 19·31, 37·43.
private def square1680 : ℕ :=
  0x10001000202000010000200000000000002010210000200000200001002010003000000000001000200010000001002000012000200000010000002010000000200000200001000010002001000000003000200000200001002000002000202000011000000010000001000010202000000000210001000000003000200000201001200000002000002000011000000000210001000010002000002000211001000000002000000010201000200000010000002000001000002000210001200010002001002010213

private def square2431 : ℕ :=
  0x440021010190028040102040006c10208004000082120100c804a020600001182a00400000810440024080004068011400b0040640022103008808813402801100080600090400200200018001046020012100100c41420b0000800820003000d000010008801d02242200910808444060182014008c004002050004010200008400c83141080c080200260210d00240006000001064001008104400a01501800080404232012008048014400a0110000360011000802004009a084040010003900080c0102002004808820412000182000100a8058020420011101804480401a304500ac040100048000c0020000c400a030600800880a422001108180600440020800680014001044068012010308c00402301000108208074029010000020001900002202500a2045006010213

private def square437 : ℕ :=
  0x8c58019a08532150242bc10451808926052242084016100870211a680305802020a10415c280ac80131b0a6220144c2809807810253

private def cube819 : ℕ :=
  0x408000100000000080000030100002040000000040000402000000800000000808000001000010000000010300000060000000000000006000000c0800000000800008000001010000000010000004020000200000000204000080c0000010000000008000103

private def cube589 : ℕ :=
  0x10200004c040800820010000c000000982020050440c088080181031000020e00000018000000060000001c100002302060040440c088280101064000000c000200104004080c8000103

private def cube1591 : ℕ :=
  0x409000100015100080102c80400000440048000800120000410012810008000038040004204200003004018000801080000000800002220008000150404100088608080000105000042102b2002104041000803084804800840000681000001200a040000205004800000816000021001201210c010008202084004d408420000a080000101061100082020a8000100044400001000000010801000180200c000042042000201c0000100081480082000048001000120022000002013408010008a80008000903

private theorem square1680_ok (x : ℕ) : residue 1680 square1680 (x ^ 2) = true := by
  apply residue_of_check (d := 11) (by decide) (by decide)
  decide +kernel

private theorem square2431_ok (x : ℕ) : residue 2431 square2431 (x ^ 2) = true := by
  apply residue_of_check (d := 12) (by decide) (by decide)
  decide +kernel

private theorem square437_ok (x : ℕ) : residue 437 square437 (x ^ 2) = true := by
  apply residue_of_check (d := 9) (by decide) (by decide)
  decide +kernel

private theorem cube819_ok (x : ℕ) : residue 819 cube819 (x ^ 3) = true := by
  apply residue_of_check (d := 10) (by decide) (by decide)
  decide +kernel

private theorem cube589_ok (x : ℕ) : residue 589 cube589 (x ^ 3) = true := by
  apply residue_of_check (d := 10) (by decide) (by decide)
  decide +kernel

private theorem cube1591_ok (x : ℕ) : residue 1591 cube1591 (x ^ 3) = true := by
  apply residue_of_check (d := 11) (by decide) (by decide)
  decide +kernel

private def root (k q : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | d + 1, lo =>
    let mid := Nat.add lo (Nat.pow 2 d)
    bif Nat.ble (Nat.pow mid k) q then root k q d mid else root k q d lo

private theorem root_pow {k x : ℕ} (hk : k ≠ 0) (d lo : ℕ)
    (hlo : lo ≤ x) (hhi : x < lo + 2 ^ d) : root k (x ^ k) d lo = x := by
  induction d generalizing lo with
  | zero =>
    rw [root]
    rw [pow_zero] at hhi
    omega
  | succ d ih =>
    rw [pow_succ] at hhi
    rw [root]
    simp only [Nat.add_eq, Nat.pow_eq]
    by_cases hmid : lo + 2 ^ d ≤ x
    · have ht := Nat.pow_le_pow_left hmid k
      rw [← Nat.ble_eq] at ht
      simp only [ht, Bool.cond_true]
      exact ih _ hmid (by omega)
    · have ht : ¬ (lo + 2 ^ d) ^ k ≤ x ^ k := mt (Nat.pow_le_pow_iff_left hk).mp hmid
      rw [← Nat.ble_eq, Bool.not_eq_true] at ht
      simp only [ht, Bool.cond_false]
      exact ih _ hlo (by omega)

private def branches (q : ℕ) : Bool :=
  (residue 1680 square1680 q && residue 2431 square2431 q && residue 437 square437 q &&
    Nat.beq q (Nat.pow (root 2 q 45 0) 2)) ||
  (residue 819 cube819 q && residue 589 cube589 q && residue 1591 cube1591 q &&
    Nat.beq q (Nat.pow (root 3 q 30 0) 3))

private theorem branches_iff {q : ℕ} (hq : q ≤ 10 ^ 27) :
    branches q = true ↔ IsSquare q ∨ ∃ x : ℕ, q = x ^ 3 := by
  simp only [branches, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.pow_eq]
  refine or_congr ⟨fun h => ⟨root 2 q 45 0, by rw [← pow_two]; exact h.2⟩, ?_⟩
    ⟨fun h => ⟨root 3 q 30 0, h.2⟩, ?_⟩
  · rintro ⟨x, rfl⟩
    rw [← pow_two] at hq ⊢
    have hx : x < 0 + 2 ^ 45 :=
      (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (hq.trans_lt (by decide))
    exact ⟨⟨⟨square1680_ok x, square2431_ok x⟩, square437_ok x⟩, by
      rw [root_pow (by decide) _ _ (Nat.zero_le _) hx]⟩
  · rintro ⟨x, rfl⟩
    have hx : x < 0 + 2 ^ 30 :=
      (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp (hq.trans_lt (by decide))
    exact ⟨⟨⟨cube819_ok x, cube589_ok x⟩, cube1591_ok x⟩, by
      rw [root_pow (by decide) _ _ (Nat.zero_le _) hx]⟩

-- Modulo 1008 = 16 * 9 * 7 the union of the two residue sets is sparse.
-- One lookup usually rejects both possibilities at once.
private def bothMask : ℕ :=
  0x8100002020020203020100202010020a00120080820008180800038180100038000103030000222120120202000000a200000809020181808200081a0003038100102020020303120000202100020a00020180920018080800038180000128000003030000322020020202110000a201001808020081808200180a010313

private theorem bothMask_square (x : ℕ) : residue 1008 bothMask (x ^ 2) = true := by
  apply residue_of_check (d := 10) (by decide) (by decide)
  decide +kernel

private theorem bothMask_cube (x : ℕ) : residue 1008 bothMask (x ^ 3) = true := by
  apply residue_of_check (d := 10) (by decide) (by decide)
  decide +kernel

/-- Residue filters followed by exact bisection in the 10^27 range. -/
def isPower (q : ℕ) : Bool := residue 1008 bothMask q && branches q

theorem isPower_iff {q : ℕ} (hq : q ≤ 10 ^ 27) :
    isPower q = true ↔ IsSquare q ∨ ∃ x : ℕ, q = x ^ 3 := by
  rw [isPower, Bool.and_eq_true, branches_iff hq]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rw [← pow_two]
    exact bothMask_square x
  · exact bothMask_cube x

end Erdos366
