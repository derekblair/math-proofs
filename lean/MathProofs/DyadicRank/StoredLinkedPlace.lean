import MathProofs.DyadicRank.StoredLinkedRows

/-! Build an unshared chain from supplied values. Every cell lies
above the reserved header interval. Further appends and the final
header write both preserve the order of all occurrences. -/
noncomputable section
namespace DyadicRank.StoredLinked
open StoredPath (Heap Chain Room Step emit emit_spec)
open StoredTrie (Cell buildRate)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n A b p k : ℕ} {s t : Heap} {m : Bank} {vs : List (Fin n)}

inductive Above (A b : ℕ) (s : Heap) : List (Fin n) → ℕ → Prop
  | nil : Above A b s [] 0
  | cons {v : Fin n} {xs : List (Fin n)} {p q : ℕ} (lo : b ≤ p)
      (h : Cell A s.endPos s.mem p v.val q 0) (tail : Above A b s xs q) :
      Above A b s (v::xs) p

theorem Above.fits (h : Above A b s vs p) : p < 2^A := by
  cases h with
  | nil => exact Nat.two_pow_pos _
  | cons _ h _ => exact (Nat.le_add_right _ _).trans_lt h.fits

theorem Above.keep (h : Above A b s vs p) (g : Step A s t k) : Above A b t vs p := by
  induction h with
  | nil => exact .nil
  | cons lo h _ ih => exact .cons lo (h.preserve g.edit g.up) ih

theorem Above.chain (h : Above A b s vs p) (hw : Window 0 b s.mem m) :
    Chain A (source m) vs p := by
  induction h with
  | nil => exact .nil
  | @cons v xs p q lo h _ ih =>
    have he := h.room.trans_eq hw.size.symm
    refine .cons ?_ ih
    change Cell A m.size m p v.val q 0
    refine ⟨h.pos,he,he,h.fits,?_,?_,?_⟩
    · rw [hw.read (w := A) (Or.inr lo),h.left]
    · rw [hw.read (w := A) (Or.inr (by omega : b ≤ p+A)),h.right]
    · rw [hw.read (w := 1) (Or.inr (by omega : b ≤ p+A+A)),h.mark]

theorem emit_fee {x y : ℕ} (hx : x < 2^A) (hy : y < 2^A) (hr : Room A s 1) :
    (emit A x y 0 s).fee = s.fee+buildRate A := by
  obtain ⟨hp,hm,ha⟩ := hr
  rw [Nat.one_mul] at hm ha
  have h := (StoredTrie.place_spec hx hy (by decide : 0 < 2^1) hp hm ha).2.2.2
  exact congrArg (s.fee + ·) h

def place (A : ℕ) (s : Heap) : List (Fin n) → ℕ × Heap
  | [] => (0,s)
  | v::vs =>
    let u := place A s vs
    (u.2.endPos,emit A v.val u.1 0 u.2)

theorem place_spec (hn : n ≤ 2^A) (hb : b ≤ s.endPos) (vs : List (Fin n))
    (hr : Room A s vs.length) :
    let z := place A s vs
    Step A s z.2 vs.length ∧ Above A b z.2 vs z.1 ∧ z.2.fee = s.fee+vs.length*buildRate A := by
  induction vs with
  | nil => exact ⟨Step.refl _ _,.nil,by simp [place]⟩
  | cons v vs ih =>
    rw [List.length_cons] at hr
    obtain ⟨hs,hi,hc⟩ := ih (hr.less (Nat.le_succ _))
    have hx := v.isLt.trans_le hn
    obtain ⟨ht,hv⟩ := emit_spec hx hi.fits (by decide : 0 < 2^1) (hs.next hr)
    refine ⟨hs.thenDo ht,.cons (hb.trans hs.up) hv (hi.keep ht),?_⟩
    change (emit A v.val (place A s vs).1 0 (place A s vs).2).fee =
      s.fee+(vs.length+1)*buildRate A
    rw [emit_fee hx hi.fits (hs.next hr),hc,Nat.succ_mul,Nat.add_assoc]

end DyadicRank.StoredLinked
