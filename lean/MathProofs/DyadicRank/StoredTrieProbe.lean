import MathProofs.DyadicRank.StoredTrieWrite
import MathProofs.DyadicRank.WordInverse

/-! Follow one child pointer for each low bit of the key, then read
the leaf tag. A zero address propagates through the rest of the path
without a bank access. This also covers short and irregular tries. -/
noncomputable section
namespace DyadicRank.StoredTrie
open Route (Trie)
open StoredHit (port)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank fetch fetch_probes load)
variable {α : Type} {A e root x y tag off w : ℕ} {m : Bank} {t : Trie α}

def node (A : ℕ) := A+1+max (1+fee A A) (fee A 1)

def field (A : ℕ) (m : Bank) (root off w : ℕ) :=
  let a := Bits.adc A root off 0
  let z := fetch w a.1 m
  (z.1.val,a.2+port A z.2)

theorem field_eq (m : Bank) (ha : root+off+w < 2^A) :
    field A m root off w = ((load w (root+off) m).val,fee A w) := by
  have h := Bits.adc_spec A root off 0 (by omega) (by omega) (by decide)
  simp only [field,h,Nat.add_zero,fetch_probes,fee,load,Nat.add_comm A]

def follow (A : ℕ) (m : Bank) (root key : ℕ) :=
  let z := Bits.zeroTest A root
  if z.1 then (0,z.2+1)
  else
    let u := field A m root (if key%2 = 0 then 0 else A) A
    (u.1,z.2+1+(1+u.2))

theorem follow_cell (h : Cell A e m root x y tag) (key : ℕ) :
    follow A m root key =
      (if key%2 = 0 then x else y,A+1+(1+fee A A)) := by
  have ha := h.fits
  unfold stride at ha
  have hz := Bits.zeroTest_spec A (by omega : root < 2^A)
  simp only [follow,hz,decide_eq_true_eq,ite_eq_right (Nat.ne_of_gt h.pos)]
  by_cases hk : key%2 = 0
  · simp only [hk,ite_true,field_eq m (by omega : root+0+A < 2^A),Nat.add_zero,h.left]
  · simp only [hk,ite_false,field_eq m (by omega : root+A+A < 2^A),h.right]

theorem follow_spec (h : Image A e m t root) (key : ℕ) :
    let z := follow A m root key
    Image A e m (if key%2 = 0 then t.lo else t.hi) z.1 ∧ z.2 ≤ node A := by
  have hv : A+1+(1+fee A A) ≤ node A := Nat.add_le_add_left (le_max_left _ _) _
  cases h with
  | nil =>
    simp only [follow,Bits.zeroTest_spec A (Nat.two_pow_pos A),decide_true,ite_true,
      Trie.lo,Trie.hi,ite_self]
    exact ⟨.nil,(Nat.le_add_right _ _).trans hv⟩
  | leaf _ h =>
    simp only [follow_cell h,Trie.lo,Trie.hi,ite_self]
    exact ⟨.nil,hv⟩
  | fork h hl hr =>
    simp only [follow_cell h,Trie.lo,Trie.hi]
    exact ⟨by split <;> assumption,hv⟩

def terminal (A : ℕ) (m : Bank) (root : ℕ) :=
  let z := Bits.zeroTest A root
  if z.1 then (false,z.2+1)
  else
    let u := field A m root (A+A) 1
    (decide (u.1 = 1),z.2+1+u.2)

theorem terminal_cell (h : Cell A e m root x y tag) :
    terminal A m root = (decide (tag = 1),A+1+fee A 1) := by
  have ha := h.fits
  unfold stride at ha
  have hz := Bits.zeroTest_spec A (by omega : root < 2^A)
  simp only [terminal,hz,decide_eq_true_eq,ite_eq_right (Nat.ne_of_gt h.pos),
    field_eq m (by omega : root+(A+A)+1 < 2^A),← Nat.add_assoc root A A,h.mark]

theorem terminal_spec (h : Image A e m t root) :
    let z := terminal A m root
    z.1 = t.value.isSome ∧ z.2 ≤ node A := by
  have hv : A+1+fee A 1 ≤ node A := Nat.add_le_add_left (le_max_right _ _) _
  cases h with
  | nil =>
    simp only [terminal,Bits.zeroTest_spec A (Nat.two_pow_pos A),decide_true,ite_true]
    exact ⟨rfl,(Nat.le_add_right _ _).trans hv⟩
  | leaf _ h =>
    dsimp only
    rw [terminal_cell h]
    exact ⟨rfl,hv⟩
  | fork h _ _ =>
    dsimp only
    rw [terminal_cell h]
    exact ⟨rfl,hv⟩

def probe (A : ℕ) (m : Bank) : ℕ → ℕ → ℕ → Bool × ℕ
  | 0, _, root => terminal A m root
  | d+1, key, root =>
    let z := follow A m root key
    let r := probe A m d (key/2) z.1
    (r.1,z.2+r.2)

theorem probe_spec (h : Image A e m t root) (d key : ℕ) :
    let z := probe A m d key root
    z.1 = (Trie.read d key t).1.isSome ∧ z.2 ≤ (d+1)*node A := by
  induction d generalizing t root key with
  | zero =>
    rw [Nat.zero_add,Nat.one_mul]
    exact terminal_spec h
  | succ d ih =>
    obtain ⟨hi,hc⟩ := follow_spec h key
    obtain ⟨he,hp⟩ := ih hi (key/2)
    simp only [probe,Trie.read,Nat.succ_mul (d+1)]
    exact ⟨he,(Nat.add_le_add hc hp).trans_eq (Nat.add_comm _ _)⟩

end DyadicRank.StoredTrie
