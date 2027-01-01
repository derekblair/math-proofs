import MathProofs.Erdos151.RamseyWeighted97

/-! Pack the independent rows as digits in base 2^33. The high bit of
each digit flags a missed test after a single subtraction, and tests
the final lower bound after a single addition. All arithmetic is on
natural numbers. The size checks prevent borrows and carries. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.Lane98
open Weight97

private abbrev Row := ℕ × ℕ
private abbrev base : ℕ := 2^33
private abbrev flag : ℕ := 2^32

private def pack (f : Row → ℕ) : List Row → ℕ
  | [] => 0
  | z :: zs => f z + base * pack f zs

private def charges (u r : ℕ) : Prices → ℕ
  | [] => 0
  | (a,_,w) :: ps =>
    w * (((flag*u - ((a*u) &&& r)) &&& (flag*u)) / flag) + charges u r ps

private def total : Prices → ℕ
  | [] => 0
  | (_,_,w) :: ps => w + total ps

def checkRows (zs : List (ℕ × ℕ)) (ps : Prices) (c b : ℕ) : Bool :=
  let u := pack (fun _ => 1) zs
  let r := pack Prod.fst zs
  let l := pack Prod.snd zs
  let value := c*l + charges u r ps + (flag-b)*u
  decide (b ≤ flag ∧ c*7 + total ps < flag) &&
    (zs.all fun z => decide (z.1 < flag ∧ z.2 ≤ 7)) &&
    (ps.all fun p => decide (p.1 < flag)) &&
    (value &&& (flag*u) == flag*u)

def check (g : List ℕ) := checkRows (allRows g)

variable {zs : List Row} {f h : Row → ℕ} {ps : Prices} {b c : ℕ}

private theorem add (f h : Row → ℕ) :
    pack f zs + pack h zs = pack (fun z => f z + h z) zs := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    simp only [pack,← ih,Nat.mul_add]
    omega

private theorem mul (d : ℕ) (f : Row → ℕ) :
    d * pack f zs = pack (fun z => d * f z) zs := by
  induction zs with
  | nil => exact Nat.mul_zero d
  | cons z zs ih =>
    simp only [pack,← ih,Nat.mul_add]
    rw [Nat.mul_left_comm d base]

private theorem const (d : ℕ) : d * pack (fun _ => 1) zs = pack (fun _ => d) zs := by
  simpa only [Nat.mul_one] using mul (zs := zs) d (fun _ => 1)

private theorem congr (eq : ∀ z ∈ zs, f z = h z) : pack f zs = pack h zs := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [pack,pack,eq z (List.mem_cons_self ..),ih (fun y i => eq y (List.mem_cons_of_mem _ i))]

private theorem sub (le : ∀ z ∈ zs, h z ≤ f z) :
    pack f zs - pack h zs = pack (fun z => f z - h z) zs := by
  have e : pack (fun z => f z - h z) zs + pack h zs = pack f zs := by
    rw [add]
    exact congr (fun z i => Nat.sub_add_cancel (le z i))
  omega

private theorem limb {a x u v : ℕ} (ha : a < base) (hx : x < base) :
    (a + base*u) &&& (x + base*v) = (a &&& x) + base * (u &&& v) := by
  let n := (a + base*u) &&& (x + base*v)
  have lo : n % base = a &&& x := by
    unfold n base
    rw [Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hx]
  have hi : n / base = u &&& v := by
    unfold n base
    rw [Nat.and_div_two_pow,Nat.add_mul_div_left _ _ (by decide),
      Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hx,zero_add,zero_add]
  rw [← lo,← hi,Nat.mod_add_div]

private theorem land (sm : ∀ z ∈ zs, f z < base ∧ h z < base) :
    pack f zs &&& pack h zs = pack (fun z => f z &&& h z) zs := by
  induction zs with
  | nil => simp [pack]
  | cons z zs ih =>
    obtain ⟨a,b⟩ := sm z (List.mem_cons_self ..)
    simp only [pack,limb a b,ih (fun y i => sm y (List.mem_cons_of_mem _ i))]

private theorem high {x : ℕ} (lt : x < base) :
    x &&& flag = if flag ≤ x then flag else 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases e : k = 32
  · subst k
    rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_two_pow]
    unfold flag base at *
    split <;> simp only [Nat.testBit_two_pow,decide_true,Bool.and_true,Nat.zero_testBit,decide_eq_true_eq,decide_eq_false_iff_not] <;> omega
  rw [Nat.testBit_two_pow]
  split
  · rw [Nat.testBit_two_pow]
    simp [Ne.symm e]
  simp [Ne.symm e]

private theorem single {a : ℕ} (small : a < flag) (rows : ∀ z ∈ zs, z.1 < flag) :
    ((flag * pack (fun _ => 1) zs - ((a * pack (fun _ => 1) zs) &&& pack Prod.fst zs)) &&&
        (flag * pack (fun _ => 1) zs)) / flag =
      pack (fun z => if a &&& z.1 == 0 then 1 else 0) zs := by
  have le (z : Row) : a &&& z.1 ≤ flag := Nat.and_le_left.trans small.le
  rw [const,const,land (fun z i => ⟨by unfold base flag at *; omega,
    (rows z i).trans (by decide)⟩),sub (fun z _ => le z),
    land (fun z _ => ⟨(Nat.sub_le _ _).trans_lt (by decide),by decide⟩)]
  have e : pack (fun z : Row => (flag - (a &&& z.1)) &&& flag) zs =
      flag * pack (fun z => if a &&& z.1 == 0 then 1 else 0) zs := by
    rw [mul]
    apply congr
    intro z _
    rw [high ((Nat.sub_le _ _).trans_lt (by decide))]
    simp only [beq_iff_eq]
    split <;> split <;> simp_all only [Nat.mul_one,Nat.mul_zero] <;> unfold flag at * <;> omega
  rw [e,Nat.mul_div_cancel_left _ (by decide)]

private theorem charge_eq (rows : ∀ z ∈ zs, z.1 < flag) (sm : ∀ p ∈ ps, p.1 < flag) :
    charges (pack (fun _ => 1) zs) (pack Prod.fst zs) ps =
      pack (fun z => price z.1 ps) zs := by
  induction ps with
  | nil =>
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      have t := ih (fun y i => rows y (List.mem_cons_of_mem _ i))
      simp only [charges] at t
      rw [charges,pack,← t,price,Nat.mul_zero]
  | cons p ps ih =>
    obtain ⟨a,s,w⟩ := p
    rw [charges,single (sm _ (List.mem_cons_self ..)) rows,
      ih (fun y i => sm y (List.mem_cons_of_mem _ i)),mul,add]
    apply congr
    intro z _
    rw [price]
    split <;> simp

private theorem extract (bound : ∀ z ∈ zs, f z < base)
    (ok : pack f zs &&& pack (fun _ => flag) zs = pack (fun _ => flag) zs) :
    ∀ z ∈ zs, flag ≤ f z := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    have u := bound z (List.mem_cons_self ..)
    rw [pack,pack,limb u (by decide),high u] at ok
    have head : flag ≤ f z := by
      by_contra no
      rw [ite_eq_right no] at ok
      unfold flag base at ok
      omega
    rw [ite_eq_left head] at ok
    have tail := ih (fun y i => bound y (List.mem_cons_of_mem _ i))
      (Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_left_cancel ok))
    intro y i
    rcases List.mem_cons.mp i with rfl|j
    · exact head
    exact tail y j

theorem lower_of_rows (ok : checkRows zs ps c b = true) :
    ∀ z ∈ zs, b ≤ c*z.2 + price z.1 ps := by
  simp only [checkRows,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨hb,cap⟩,rows⟩,sm⟩,ok⟩ := ok
  rw [charge_eq (fun z i => (rows z i).1) sm,const,const,mul,add,add] at ok
  have h := extract (f := fun z => c*z.2 + price z.1 ps + (flag-b)) (zs := zs) (by
    intro z i
    have le : price z.1 ps ≤ total ps := by
      clear ok sm cap
      induction ps with
      | nil => exact Nat.le_refl _
      | cons p ps ih =>
        obtain ⟨a,s,w⟩ := p
        rw [price,total]
        split <;> omega
    have := Nat.mul_le_mul_left c (rows z i).2
    unfold base flag at *
    omega) ok
  intro z i
  have := h z i
  omega

theorem lower_of_check {g : List ℕ} (ok : check g ps c b = true) : lower g ps c b = true :=
  List.all_eq_true.mpr (fun z i => decide_eq_true (lower_of_rows ok z i))

end Erdos151.ActiveCuts.RowMasks.CutSearch.Lane98
