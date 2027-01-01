import MathProofs.DyadicRank.PrimeResume

/-! Store each unread prime in the space that the next update will
add to the two CRT fields. The prime at the top of the stack sits
immediately above those fields. Earlier primes stay at fixed offsets. -/
noncomputable section
namespace DyadicRank.Radix.PrimeTape.Overlay
open Arena
variable {W : Type} {b i k L : ℕ} {qs : List ℕ}

def room (b k i : ℕ) := k - b*i

theorem partition (h : b*i ≤ k) : 2*room b k i + 2*(b*i) = 2*k := by
  rw [← Nat.mul_add,room,Nat.sub_add_cancel h]

theorem grow (h : b*(i+1) ≤ k) : room b k (i+1) + b = room b k i := by
  unfold room
  rw [Nat.mul_succ] at h ⊢
  omega

/-- A left fold pushes the next prime below the earlier entries.
The unbounded version describes the contents of a prefix in proofs. -/
def stack (b : ℕ) (qs : List ℕ) (i : ℕ) :=
  (qs.take i).foldl (fun u q => q + 2^(2*b)*u) 0

def load (b k : ℕ) (qs : List ℕ) : Word (2*k) :=
  qs.foldl (fun u q => narrow (2*k) (q + 2^(2*b)*u.val)) (narrow (2*k) 0)

def Cells (b : ℕ) (qs : List ℕ) : Prop := ∀ i (hi : i < qs.length), qs[i] < 2^(2*b)

theorem stack_succ (b : ℕ) (hi : i < qs.length) :
    stack b qs (i+1) = qs[i] + 2^(2*b)*stack b qs i := by
  simp only [stack,List.take_succ_eq_append_getElem hi,List.foldl_append,
    List.foldl_cons,List.foldl_nil]

theorem block_lt {x y d e : ℕ} (hx : x < 2^d) (hy : y < 2^e) :
    x + 2^d*y < 2^(d+e) := by
  rw [pow_add]
  calc
    _ < 2^d + 2^d*y := Nat.add_lt_add_right hx _
    _ = 2^d*(y+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hy

theorem stack_lt (hc : Cells b qs) (i : ℕ) (hi : i ≤ qs.length) :
    stack b qs i < 2^(2*(b*i)) := by
  induction i with
  | zero => simp [stack]
  | succ i ih =>
    rw [stack_succ b hi,show 2*(b*(i+1)) = 2*b+2*(b*i) by ring]
    exact block_lt (hc i hi) (ih (Nat.le_of_lt hi))

/-- No push of the word writer loses any high bits. -/
theorem load_take (hc : Cells b qs) (i : ℕ) (hi : i ≤ qs.length) (hk : b*i ≤ k) :
    (load b k (qs.take i)).val = stack b qs i := by
  induction i with
  | zero =>
    rw [List.take_zero]
    exact narrow_ok (2*k) 0 (by positivity)
  | succ i ih =>
    have hu := ih (Nat.le_of_lt hi) ((Nat.mul_le_mul_left b (Nat.le_succ i)).trans hk)
    have hl := (stack_lt hc (i+1) hi).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 2 hk))
    rw [List.take_succ_eq_append_getElem hi,load,List.foldl_append]
    change (narrow (2*k) (qs[i] + 2^(2*b)*(load b k (qs.take i)).val)).val = _
    rw [hu,← stack_succ b hi]
    exact narrow_ok _ _ hl

theorem unstack (hc : Cells b qs) (hi : i < qs.length) :
    stack b qs (i+1) / 2^(2*b) = stack b qs i ∧
    stack b qs (i+1) % 2^(2*b) = qs[i] :=
  (Nat.div_mod_unique (by positivity : 0 < 2^(2*b))).mpr ⟨(stack_succ b hi).symm,hc i hi⟩

/-- The address is separate. Only the workspace accompanies the double word. -/
abbrev Payload (W : Type) (k : ℕ) := Word (2*k) × W

def store (d u : ℕ) (s : Live W L k) : Payload W k :=
  let z := Arena.encode d (s.value.val,s.modulus.val)
  (narrow (2*k) (z.val + 2^(2*d)*u),s.work)

def upper (d : ℕ) (p : Payload W k) := p.1.val / 2^(2*d)

def readLive (d : ℕ) (j : Word L) (p : Payload W k) : Live W L k :=
  let z := Arena.decode d (narrow (2*d) p.1.val)
  ⟨j,narrow k z.2,narrow k z.1,p.2⟩

theorem read_store (s : Live W L k) {u : ℕ} (hk : b*i ≤ k) (hu : u < 2^(2*(b*i)))
    (hx : s.value.val < 2^room b k i) (hm : s.modulus.val < 2^room b k i) :
    let d := room b k i
    upper d (store d u s) = u ∧ readLive d s.pos (store d u s) = s := by
  intro d
  let z := Arena.encode d (s.value.val,s.modulus.val)
  have ht : z.val + 2^(2*d)*u < 2^(2*k) := by
    have he := block_lt z.isLt hu
    rw [partition hk] at he
    exact he
  have hd := (Nat.div_mod_unique (by positivity : 0 < 2^(2*d))).mpr
    (And.intro (rfl : z.val + 2^(2*d)*u = z.val + 2^(2*d)*u) z.isLt)
  have hv : (store d u s).1.val = z.val + 2^(2*d)*u := narrow_ok _ _ ht
  have hl : narrow (2*d) (store d u s).1.val = z := Fin.ext (by rw [hv]; exact hd.2)
  have em : narrow k s.modulus.val = s.modulus := Fin.ext (narrow_ok _ _ s.modulus.isLt)
  have ex : narrow k s.value.val = s.value := Fin.ext (narrow_ok _ _ s.value.isLt)
  have ez : Arena.decode d z = (s.value.val,s.modulus.val) :=
    Arena.decode_encode d (s.value.val,s.modulus.val) hx hm
  refine ⟨?_,?_⟩
  · rw [upper,hv,hd.1]
  · have ec : Arena.decode d (narrow (2*d) (store d u s).1.val) =
        (s.value.val,s.modulus.val) := by rw [hl,ez]
    change (⟨s.pos,narrow k (Arena.decode d (narrow (2*d) (store d u s).1.val)).2,
      narrow k (Arena.decode d (narrow (2*d) (store d u s).1.val)).1,s.work⟩ : Live W L k) = s
    rw [ec,em,ex]

end DyadicRank.Radix.PrimeTape.Overlay
