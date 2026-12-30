import URMPostorderBank

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
variable {b d w n : ℕ} {α : Type}

/-- A full binary multiplexer, addressed from the high bit down.
Each internal node selects one width-bit bundle at four gates per
bit. Both children are charged independently of the address. -/
def select (width : ℕ) : (n : ℕ) → BitVec n → (BitVec n → Block α) → Block α
  | 0, _, f => f 0
  | n+1, x, f =>
    let l := select width n (x.setWidth n) (fun i => f (BitVec.cons false i))
    let r := select width n (x.setWidth n) (fun i => f (BitVec.cons true i))
    ⟨if x.msb then r.bits else l.bits, l.gates + r.gates + 4*width⟩

theorem select_bits (width n : ℕ) (x : BitVec n) (f : BitVec n → Block α) :
    (select width n x f).bits = (f x).bits := by
  induction n with
  | zero => rw [BitVec.eq_nil x]; rfl
  | succ n ih =>
    simp only [select, ih]
    have e := BitVec.cons_msb_setWidth x
    cases h : x.msb <;> rw [h] at e <;> simp [e]

theorem select_gates (width n k : ℕ) (x : BitVec n) (f : BitVec n → Block α)
    (pay : ∀ i, (f i).gates + 4*width = k) :
    (select width n x f).gates + 4*width = 2^n*k := by
  induction n with
  | zero => simpa only [select, pow_zero, one_mul] using pay 0
  | succ n ih =>
    have l := ih (x.setWidth n) (fun i => f (BitVec.cons false i)) (fun _ => pay _)
    have r := ih (x.setWidth n) (fun i => f (BitVec.cons true i)) (fun _ => pay _)
    rw [pow_succ',mul_assoc]
    simp only [select]
    omega

def stripe (b d w : ℕ) := branches b * rowBits b d w
def bankBits (b d w : ℕ) := 2 + 2^stateBits b * (2^stateBits b * stripe b d w)

/-- Occupied slots carry the fixed fields of Item. Padding records
the length without a separate counter, including the full case. -/
def padded (n : ℕ) (xs : List α) : Fin n → Option α := fun i => xs[i.val]?

theorem padded_inj {xs ys : List α} (hx : xs.length ≤ n) (hy : ys.length ≤ n)
    (h : padded n xs = padded n ys) : xs = ys := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · exact congrFun h ⟨i,hi⟩
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

abbrev Image (b d w : ℕ) :=
  (Bool × Bool) × (Address b → Address b → Fin (branches b) → Option (Item b d w))

def image (z : Bank b d w) : Image b d w :=
  (match z.mode with
    | .start => (false,false)
    | .one => (false,true)
    | .two a => (true,a), fun i j => padded (branches b) (z.rows i j))

theorem image_inj {z y : Bank b d w} (hz : Short z) (hy : Short y)
    (h : image z = image y) : z = y := by
  obtain ⟨a,f⟩ := z
  obtain ⟨c,g⟩ := y
  have eq : f = g := by
    funext i j
    exact padded_inj (hz i j) (hy i j) (congrFun (congrFun (congrArg Prod.snd h) i) j)
  subst g
  cases a <;> cases c <;> simp_all [image]

def fetch (z : Image b d w) (i j : Address b) : Block (List (Option (Item b d w))) :=
  select (stripe b d w) (stateBits b) i fun u =>
    select (stripe b d w) (stateBits b) j fun v => ⟨List.ofFn (z.2 u v),0⟩

theorem fetch_bits (z : Image b d w) (i j : Address b) :
    (fetch z i j).bits = List.ofFn (z.2 i j) := by simp only [fetch, select_bits]

theorem fetch_le (z : Image b d w) (i j : Address b) :
    (fetch z i j).gates ≤ 4 * bankBits b d w := by
  let s := stripe b d w
  let f := fun u : Address b => select s (stateBits b) j fun v => Block.mk (List.ofFn (z.2 u v)) 0
  have pay (u : Address b) : (f u).gates + 4*s = 2^stateBits b * (4*s) :=
    select_gates s _ _ j _ (fun _ => Nat.zero_add _)
  have h : (fetch z i j).gates + 4*s = 2^stateBits b * (2^stateBits b * (4*s)) :=
    select_gates _ _ _ i f pay
  unfold bankBits
  rw [show 4 * (2 + 2^stateBits b * (2^stateBits b * stripe b d w)) =
      8 + 2^stateBits b * (2^stateBits b * (4*s)) by unfold s; ring]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.select_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.select_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.fetch_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.fetch_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.padded_inj
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.image_inj
