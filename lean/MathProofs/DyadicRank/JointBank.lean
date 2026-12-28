import MathProofs.DyadicRank.ShiftRate

/-! A single shift register drives a whole family of computations.
Use width zero in the bank trace so the client accounts separately
for its shared modulus and its vector of values. -/
noncomputable section
namespace DyadicRank.Radix.Joint
open Arena (Word)
open PrimeTape (Entry)
open PrimeTape.Shift
variable {S : Type} {b L t : ℕ} {qs : List ℕ}

/-- Only the reference fold on plain naturals needs a default case.
The driver passes certified entries directly to its client. -/
def dispatch (next : Entry → S → S) (q : ℕ) (s : S) : S :=
  if hp : q.Prime then next ⟨q,hp⟩ s else s

theorem dispatch_prime (next : Entry → S → S) (q : ℕ) (hp : q.Prime) (s : S) :
    dispatch next q s = next ⟨q,hp⟩ s := by
  simp only [dispatch,dite_eq_left hp]

def drive (b : ℕ) (next : Entry → S → S) (u : Word L) (s : S)
    (g : ReadyBank b 0 u) : S :=
  if ht : (sense b u).1 = true then
    drive b next (popCell b u) (next ⟨(PrimeTape.Shift.recover b u).1,(nextCell g ht).1⟩ s)
      (nextCell g ht).2.2
  else s
termination_by u.val
decreasing_by exact (nextCell g ht).2.1

theorem drive_prefix (next : Entry → S → S) (h : ∀ q ∈ qs, q.Prime)
    (hb : ∀ q ∈ qs, q ≤ 2^b) (i : ℕ) (hi : i ≤ qs.length) (hl : b*i ≤ L) :
    ∀ (u : Word L), u = atPrefix b L qs i → ∀ (s : S) (g : ReadyBank b 0 u),
      drive b next u s g = (qs.take i).foldr (dispatch next) s := by
  induction i with
  | zero =>
    intro u hu s g
    subst u
    have hn : (sense b (atPrefix b L qs 0)).1 ≠ true := by
      rw [PrimeTape.Shift.empty]
      exact (by decide : false ≠ true)
    rw [drive,dite_eq_right hn,List.take_zero,List.foldr_nil]
  | succ i ih =>
    intro u hu s g
    subst u
    have hj : i < qs.length := hi
    obtain ⟨hs,hr,he,_⟩ := read_succ h hb hj hl
    have ht : (sense b (atPrefix b L qs (i+1))).1 = true := congrArg Prod.fst hs
    have hp := h _ (List.getElem_mem hj)
    have hq : (⟨(PrimeTape.Shift.recover b (atPrefix b L qs (i+1))).1,(nextCell g ht).1⟩ : Entry) =
        ⟨qs[i],hp⟩ := Subtype.ext (congrArg Prod.fst hr)
    rw [drive,dite_eq_left ht,hq,List.take_succ_eq_append_getElem hj,List.foldr_append]
    simp only [List.foldr_cons,List.foldr_nil,dispatch_prime next _ hp]
    exact ih (Nat.le_of_lt hj) ((Nat.mul_le_mul_left b (Nat.le_succ i)).trans hl)
      _ he _ (nextCell g ht).2.2

def sweep (next : Entry → S → S) (s : S) (h : ∀ q ∈ qs, q.Prime)
    (hb : ∀ q ∈ qs, q ≤ 2^b) (ht : qs.length = t) (old : Word (b*t)) :=
  drive b next (fill b qs old) s ⟨_,fill_trace h hb ht 0 old⟩

theorem sweep_eq (next : Entry → S → S) (s : S) (h : ∀ q ∈ qs, q.Prime)
    (hb : ∀ q ∈ qs, q ≤ 2^b) (ht : qs.length = t) (old : Word (b*t)) :
    sweep next s h hb ht old = qs.foldr (dispatch next) s := by
  have he := drive_prefix next h hb t ht.symm.le le_rfl _ (fill_full h hb ht old)
    s ⟨_,fill_trace h hb ht 0 old⟩
  rw [List.take_of_length_le ht.le] at he
  exact he

/-- Seed all registers, read and write each on every pop, and
read only the values at exit. The common modulus has no decoder. -/
def ports (k t s : ℕ) := (s+1)*k + t*(2*((s+1)*k)) + s*k

def transport (b k t s : ℕ) := units b 0 t + ports k t s

def storageBits (b k t s : ℕ) := b*t + 1 + (s+1)*k

theorem bank_account (h : ∀ q ∈ qs, q.Prime) (hb : ∀ q ∈ qs, q ≤ 2^b)
    (ht : qs.length = t) (old : Word (b*t)) (k s : ℕ) :
    ∃ c, Trace b 0 (fill b qs old) c ∧
      1 + writeUnits b (b*t) 0 qs + c + ports k t s = transport b k t s := by
  obtain ⟨c,hc,he⟩ := account h hb ht 0 old
  exact ⟨c,hc,congrArg (· + ports k t s) he⟩

theorem storageBits_le {k : ℕ} (hl : b*t+1 ≤ k) (s : ℕ) :
    storageBits b k t s ≤ (s+2)*k :=
  (Nat.add_le_add_right hl ((s+1)*k)).trans_eq (by ring)

/-- Compare s+1 independent runs with a single bank and modulus. -/
theorem transport_saving (b k t s : ℕ) :
    (s+1)*units b k t =
      transport b k t (s+1) + s*(units b 0 t + k + t*(2*k)) := by
  unfold transport ports units
  ring

end DyadicRank.Radix.Joint
