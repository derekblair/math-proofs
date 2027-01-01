import MathProofs.DyadicRank.Directory

/-! Read the key list or execute a dot product directly in the arena.
A dot product uses two row searches, then one list read and H branch
reads per key. Adder columns are recorded separately. -/
namespace DyadicRank.Arena
open Route Heap
variable {n : ℕ} {h : Heap n} {p : ℕ} {b : Panel n}

def unpack (h : Heap n) : ℕ → ℕ → List (Fin n) × ℕ
  | 0, _ => ([],0)
  | q+1, i =>
    if i = 0 then ([],0) else
    let a := h.read i
    if e : a.1 < n then
      let l := unpack h q a.2
      (⟨a.1,e⟩ :: l.1, l.2+1)
    else ([],1)

theorem unpack_eq (q : ℕ) {xs : List (Fin n)} (hx : Chain h p xs) (hq : xs.length ≤ q) :
    unpack h q p = (xs,xs.length) := by
  induction q generalizing p xs with
  | zero =>
    have ht := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hq)
    subst xs
    rfl
  | succ q ih =>
    cases xs with
    | nil => simp [unpack,show p = 0 from hx]
    | cons x xs =>
      obtain ⟨hp,hk,hl⟩ := hx
      simp [unpack,hp,hk,x.isLt,ih hl (by simpa using hq)]

def extract (h : Heap n) (p : ℕ) (x : Fin n) :=
  let a := h.seek (height n) x.val p
  let t := unpack h n (h.read a.1).1
  (t.1,a.2+1+t.2)

theorem extract_eq (i : Index h p b) (x : Fin n) (hd : (row b x).keys.Nodup) :
    extract h p x = ((row b x).keys, height n+1+(row b x).keys.length) := by
  have hn : (row b x).keys.length ≤ n := by
    rw [← List.toFinset_card_of_nodup hd]
    simpa using Finset.card_le_univ (row b x).keys.toFinset
  have he := unpack_eq _ (i.spec x).keys hn
  simp only [get,addr] at he
  simp only [extract,he,seek_ticks]

structure Sum where
  value : ℕ
  reads : ℕ
  columns : ℕ
  deriving DecidableEq

def scan (h : Heap n) (root : ℕ) : ℕ → ℕ → Sum
  | 0, _ => ⟨0,0,0⟩
  | q+1, i =>
    if i = 0 then ⟨0,0,0⟩ else
    let k := h.read i
    let b := h.seek (height n) k.1 root
    let s := scan h root q k.2
    let w := Bits.adc (height n+1) s.value 0 (if b.1 ≠ 0 then 1 else 0)
    ⟨w.1,1+b.2+s.reads,w.2+s.columns⟩

theorem scan_eq (q : ℕ) {xs : List (Fin n)} (hx : Chain h p xs) (hq : xs.length ≤ q)
    {c : Cell} {r : Row n} (hr : Resident h c r) :
    scan h c.2 q p = ⟨(hits r xs).1,xs.length*(height n+1),(hits r xs).2⟩ := by
  induction q generalizing p xs with
  | zero =>
    have ht := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hq)
    subst xs
    simp [scan,hits]
  | succ q ih =>
    cases xs with
    | nil => simp [scan,hits,show p = 0 from hx]
    | cons x xs =>
      obtain ⟨hp,hk,hl⟩ := hx
      have he : ((h.seek (height n) x.val c.2).1 ≠ 0) ↔
          (fetch r.seen x).1.isSome = true := by
        change _ ↔ member r x = true
        rw [← hr.seen]
        exact decide_eq_true_iff.symm
      simp only [scan,hp,ite_false,hk,he,ih hl (by simpa using hq),hits,
        List.length_cons,seek_ticks,Nat.succ_mul]
      congr 1 <;> omega

def query (h : Heap n) (p : ℕ) (x y : Fin n) :=
  let a := h.seek (height n) x.val p
  let b := h.seek (height n) y.val p
  let t := scan h (h.read b.1).2 n (h.read a.1).1
  Sum.mk t.value (a.2+1+(b.2+1)+t.reads) t.columns

theorem query_eq (i : Index h p b) (x y : Fin n) (hx : Route.Good (row b x)) (hy : Route.Good (row b y)) :
    let t := query h p x y
    (t.value : ℤ) = (dot b x y).1 ∧ t.reads = (dot b x y).2 ∧ t.columns ≤ t.reads := by
  have hn : (row b x).keys.length ≤ n := by
    rw [← List.toFinset_card_of_nodup hx.1]
    simpa using Finset.card_le_univ (row b x).keys.toFinset
  have he := scan_eq _ (i.spec x).keys hn (i.spec y)
  simp only [get,addr] at he
  simp only [query,he,dot,seek_ticks,fetch_cost,(hits_spec _ hy _ hx.1).2]
  exact ⟨trivial,trivial,Nat.le_add_left _ _⟩

end DyadicRank.Arena
