import MathProofs.DyadicRank.StoredNetLayout

/-! A net reads previously allocated addresses, possibly repeated.
It reserves an interval of scratch, exposing its outputs by offset.
The cost is the actual instruction count, including input copies. -/
namespace DyadicRank.StoredNet
open Tape (Code run)
open Tape.Formula (File slot)
open Tape.Ram (SimpleCode)
variable {I O J K : Type} {k s t : ℕ}

structure Net (I O : Type) where
  cost : ℕ
  pos : O → ℕ
  emit : {J : Type} → (k s : ℕ) → (I → File J k) → Code (File J k) → Code (File J k)
  eval : {K : Type} → [CommRing K] → (I → K) → O → K

def Live (s : ℕ) : File J k → Prop
  | .inl _ => True
  | .inr j => j.val < s

theorem Live.weaken {i : File J k} (h : Live s i) (hs : s ≤ t) : Live t i := by
  cases i with
  | inl _ => trivial
  | inr _ => exact lt_of_lt_of_le h hs

theorem Live.ne {i : File J k} (h : Live s i) (hs : s ≤ k) : i ≠ slot J k s := by
  intro e
  subst i
  change s % (k+1) < s at h
  rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hs)] at h
  exact lt_irrefl s h

theorem live_slot {i : ℕ} (hi : i < s) (hs : s ≤ k+1) : Live s (slot J k i) := by
  change i % (k+1) < s
  rw [Nat.mod_eq_of_lt (hi.trans_le hs)]
  exact hi

def Keeps (s : ℕ) (x y : File J k → K) := ∀ i, Live s i → y i = x i

theorem Keeps.chain {x y z : File J k → K} (h : Keeps s x y) (g : Keeps t y z)
    (hs : s ≤ t) : Keeps s x z :=
  fun i hi => (g i (hi.weaken hs)).trans (h i hi)

def Sized (f : Code J → Code J) (n : ℕ) :=
  ∀ u, SimpleCode u → SimpleCode (f u) ∧ (f u).length = n + u.length

theorem Sized.chain {a b : Code J → Code J} {m n : ℕ} (ha : Sized a m) (hb : Sized b n) :
    Sized (fun u => a (b u)) (m+n) := by
  intro u hu
  obtain ⟨hs,hl⟩ := hb u hu
  obtain ⟨ht,he⟩ := ha _ hs
  exact ⟨ht,he.trans (by rw [hl,Nat.add_assoc])⟩

def Net.Valid (a : Net I O) (K : Type) [CommRing K] :=
  (∀ o, a.pos o < a.cost) ∧
  ∀ {J : Type} [DecidableEq J] {k s : ℕ} (f : I → File J k), (∀ i, Live s (f i)) →
    s+a.cost ≤ k+1 → ∀ x : File J k → K,
    Sized (a.emit k s f) a.cost ∧ ∃ y : File J k → K,
      (∀ u, run (a.emit k s f u) x = run u y) ∧ Keeps s x y ∧
      ∀ o, y (slot J k (s+a.pos o)) = a.eval (x ∘ f) o

end DyadicRank.StoredNet
