import MathProofs.DyadicRank.StoredOrderBits

/-! Match the remaining length and the list spine in lockstep. Once
a duplicate has been seen the flag stays down. A length mismatch is
rejected even if all the tested keys were distinct. -/
noncomputable section
namespace DyadicRank.StoredOrder
open Batch (bits)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {A k n : ℕ} {a : Bank}

def scan (A k : ℕ) : ℕ → List (Fin n) → Bool → Bank → Bool × Bank × ℕ
  | 0, xs, ok, a => (ok && xs.isEmpty,a,2)
  | _+1, [], _, a => (false,a,2)
  | m+1, x::xs, ok, a =>
    let z := mark A k x a
    let t := scan A k m xs (ok && z.1) z.2.1
    (t.1,t.2.1,z.2.2+t.2.2)

theorem scan_spec (m : ℕ) (xs : List (Fin n)) (ok : Bool)
    (hd : k+n ≤ a.size) (ha : k+n < 2^A) :
    let z := scan A k m xs ok a
    (z.1 = true ↔ ok = true ∧ xs.length = m ∧ xs.Nodup ∧ ∀ y ∈ xs, free k a y) ∧
      Window k (k+n) a z.2.1 ∧ z.2.2 = min m xs.length * markFee A (bits n) + 2 := by
  induction m generalizing xs ok a with
  | zero =>
    cases xs <;> simp [scan,Window.refl]
  | succ m ih =>
    cases xs with
    | nil => simp [scan,Window.refl]
    | cons x xs =>
      obtain ⟨he,hw,hf,hc⟩ := mark_spec x hd ha
      obtain ⟨hb,ht,hs⟩ := ih xs (ok && (mark A k x a).1) (hd.trans_eq hw.size.symm)
      simp only [scan,hb,Bool.and_eq_true,he,List.length_cons,Nat.succ.injEq,
        List.nodup_cons,List.forall_mem_cons,hf]
      refine ⟨?_,hw.trans ht,?_⟩
      · constructor
        · rintro ⟨⟨ho,hx⟩,hl,hu,h⟩
          exact ⟨ho,hl,⟨fun hh => (h x hh).1 rfl,hu⟩,hx,fun y hy => (h y hy).2⟩
        · rintro ⟨ho,hl,⟨hn,hu⟩,hx,h⟩
          exact ⟨⟨ho,hx⟩,hl,hu,fun y hy => ⟨fun eq => hn (eq ▸ hy),h y hy⟩⟩
      · rw [hs,hc,show min (m+1) (xs.length+1) = min m xs.length+1 by omega,Nat.succ_mul]
        omega

def validate (A k : ℕ) (xs : List (Fin n)) (a : Bank) :=
  let z := clear A k (bits n) n a
  let t := scan A k n xs true z.1
  (t.1,t.2.1,z.2+t.2.2)

def cost (A n m : ℕ) := n*resetFee A (bits n) + min n m * markFee A (bits n) + 3

theorem validate_spec (xs : List (Fin n)) (hd : k+n ≤ a.size) (ha : k+n < 2^A) :
    let z := validate A k xs a
    (z.1 = true ↔ xs.length = n ∧ xs.Nodup) ∧ Window k (k+n) a z.2.1 ∧
      z.2.2 = cost A n xs.length := by
  obtain ⟨hw,hz,hc⟩ := clear_spec (bits n) hd ha
  obtain ⟨he,ht,hs⟩ := scan_spec n xs true (hd.trans_eq hw.size.symm) ha
  dsimp only [validate]
  exact ⟨he.trans ⟨fun h => ⟨h.2.1,h.2.2.1⟩,fun h =>
    ⟨rfl,h.1,h.2,fun x _ => hz _ x.isLt⟩⟩,hw.trans ht,by rw [hc,hs,cost]; omega⟩

end DyadicRank.StoredOrder
