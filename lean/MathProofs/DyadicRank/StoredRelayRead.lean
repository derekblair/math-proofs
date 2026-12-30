import MathProofs.DyadicRank.StoredHitMatrix

/-! Read a contiguous residue vector using one address register. A
repeated label takes its first value. Absent labels decode to zero.
The index in the specification never enters the address calculation. -/
noncomputable section
namespace DyadicRank.StoredRelay
open StoredHit (port cellFee putColumn putColumn_spec)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window fetch fetch_probes load)
variable {I : Type} [DecidableEq I] {A b c q : ℕ} {m : Bank}

def read (A b q : ℕ) (m : Bank) : List I → ℕ → (I → ZMod q) × ℕ
  | [], _ => (fun _ => 0,0)
  | i::is, c =>
    let u := fetch b c m
    let a := Bits.adc A c b 0
    let z := read A b q m is a.1
    (fun x => if i = x then (u.1.val : ZMod q) else z.1 x,port A u.2+a.2+z.2)

theorem read_spec (q : ℕ) (m : Bank) (xs : List I) (hc : c+xs.length*b < 2^A) :
    let z := read A b q m xs c
    z.2 = xs.length*cellFee A b ∧ ∀ x,
      z.1 x = if x ∈ xs then ((load b (c+xs.idxOf x*b) m).val : ZMod q) else 0 := by
  induction xs generalizing c with
  | nil => simp [read]
  | cons i is ih =>
    rw [List.length_cons,Nat.succ_mul] at hc
    have h := Bits.adc_spec A c b 0 (by omega) (by omega) (by decide)
    obtain ⟨ht,hr⟩ := ih (c := c+b) (by omega)
    simp only [read,h,Nat.add_zero,ht,fetch_probes,List.length_cons]
    refine ⟨?_,?_⟩
    · rw [Nat.succ_mul,Nat.add_comm]
      rfl
    intro x
    by_cases e : i = x
    · subst x
      simp [load]
    · have he : c+(i::is).idxOf x*b = c+b+is.idxOf x*b := by
        simp only [List.idxOf_cons,beq_iff_eq,ite_eq_right e,Nat.succ_mul]
        omega
      rw [ite_eq_right e,hr,he]
      simp only [List.mem_cons,Ne.symm e,false_or]

def cost (A b : ℕ) := cellFee A b + cellFee A b

def relay (A b c : ℕ) (xs : List I) (f : I → ZMod q) (m : Bank) :=
  let z := putColumn A b f xs c m
  let u := read A b q z.1 xs c
  (u.1,z.1,z.2+u.2)

theorem relay_spec [NeZero q] (hq : q ≤ 2^b) (xs : List I) (f : I → ZMod q)
    (hf : ∀ x ∉ xs, f x = 0) (hm : c+xs.length*b ≤ m.size) (hc : c+xs.length*b < 2^A) :
    let z := relay A b c xs f m
    z.1 = f ∧ Window c (c+xs.length*b) m z.2.1 ∧ z.2.2 = xs.length*cost A b := by
  obtain ⟨hw,ht,he⟩ := putColumn_spec hq f xs hm hc
  obtain ⟨hp,hr⟩ := read_spec q (putColumn A b f xs c m).1 xs hc
  refine ⟨?_,hw,?_⟩
  · funext x
    dsimp only [relay]
    rw [hr]
    split
    · next hx => rw [(he x hx).2.2.2,ZMod.natCast_zmod_val]
    · next hx => exact (hf x hx).symm
  · dsimp only [relay]
    rw [ht,hp,cost,Nat.mul_add]

end DyadicRank.StoredRelay
