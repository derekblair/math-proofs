import MathProofs.TomarPencil.Sight

/-! Number the 27 cross-group pairs in three blocks of nine. Each pair
occurs in exactly one of the three packets. -/
namespace TomarPencil.Tiles
open Bands

def src (n : ℕ) : Cell := ⟨(if n < 18 then 0 else 3) + n/3%3,by split <;> omega⟩
def dst (n : ℕ) : Cell := ⟨(if n < 9 then 3 else 6) + n%3,by split <;> omega⟩
theorem separate : ∀ n : Fin 27, (src n.val).val/3 ≠ (dst n.val).val/3 := by decide

def meet (m : ℕ) (i j : Cell) :=
  (plain m).positions i &&& (plain m).positions j != 0

theorem meet_eq (m i j) :
    meet m i j = true ↔ ∃ t, (plain m).has t i = true ∧ (plain m).has t j = true := by
  rw [meet,bne_iff_ne]
  constructor
  · intro e
    obtain ⟨t,k⟩ := Nat.exists_testBit_of_ne_zero e
    rw [Nat.testBit_and,Bool.and_eq_true] at k
    have lt : t < 9 := by
      by_contra! h
      have a : (plain m).positions i < 512 := Nat.mod_lt _ (by decide)
      have b := Nat.testBit_lt_two_pow (a.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) h))
      exact Bool.noConfusion (b.symm.trans k.1)
    exact ⟨⟨t,lt⟩,k⟩
  rintro ⟨t,a,b⟩ e
  have k := congrArg (fun w : ℕ => w.testBit t.val) e
  simp only [Nat.testBit_and,Nat.zero_testBit] at k
  exact Bool.noConfusion (k.symm.trans (Bool.and_eq_true_iff.mpr ⟨a,b⟩))

def edges (m : ℕ) := join 1 (fun n => (meet m (src n) (dst n)).toNat) 27

theorem edges_bit (m n : ℕ) :
    (edges m).testBit n = true ↔ n < 27 ∧ meet m (src n) (dst n) = true := by
  rw [edges,bit_join (by decide : 0 < 1)]
  · simp only [Nat.div_one,Nat.mod_one]
    cases meet m (src n) (dst n) <;> simp
  intro i j h
  apply Nat.testBit_lt_two_pow
  exact (show (meet m (src i) (dst i)).toNat < 2 by cases meet m (src i) (dst i) <;> decide).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) h)

def rest (a b : ℕ) := (2^27-1) ^^^ (a ||| b)

end TomarPencil.Tiles

namespace TomarPencil.Board.Numbered
open Tiles
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {B : Board P L}
  {s : Columns.TypeCode} (N : B.Numbered (profile s)) {p : Fin 3} {x : Cell} {m : ℕ}

theorem connection (v : N.InPanel p x m) (i j : Cell) :
    meet m i j = true ↔ B.Together (N.packet p) (N.zero i) (N.zero j) := by
  obtain ⟨V,_,k⟩ := v
  rw [meet_eq]
  constructor
  · rintro ⟨t,u,w⟩
    exact ⟨_,V.mem t,(k t i).mpr u,(k t j).mpr w⟩
  rintro ⟨l,hl,u,w⟩
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp
    (V.grid ▸ hl : l ∈ Finset.univ.image V.cell)
  exact ⟨t,(k t i).mp u,(k t j).mp w⟩

theorem split (h : B.Valid) {x : Fin 3 → Cell} {r : Picture}
    (v : ∀ i, N.InPanel i (x i) (r i)) :
    edges (r 0) &&& edges (r 1) = 0 ∧ rest (edges (r 0)) (edges (r 1)) = edges (r 2) := by
  have part (n : ℕ) (hn : n < 27) :
      ∃! p, (edges (r p)).testBit n = true := by
    have ne := separate ⟨n,hn⟩
    have dif : N.zero (src n) ≠ N.zero (dst n) :=
      N.inj.ne (fun e => ne (congrArg (fun z : Cell => z.val/3) e))
    obtain ⟨l,⟨⟨p,a⟩,b,c⟩,u⟩ :=
      h.complete _ (N.mem _) _ (N.mem _) dif (N.cross _ _ ne)
    obtain ⟨q,rfl⟩ := N.packet.surjective p
    refine ⟨q,(edges_bit ..).mpr ⟨hn,(N.connection (v q) _ _).mpr ⟨l,a,b,c⟩⟩,?_⟩
    intro k t
    obtain ⟨y,g,f⟩ := (N.connection (v k) _ _).mp ((edges_bit ..).mp t).2
    have e := u y ⟨⟨_,g⟩,f⟩
    subst y
    exact N.packet.injective (h.index _ _ _ g a)
  have result (n : ℕ) :
      ((edges (r 0) &&& edges (r 1)).testBit n = (0 : ℕ).testBit n) ∧
      (rest (edges (r 0)) (edges (r 1))).testBit n = (edges (r 2)).testBit n := by
    rw [Nat.testBit_and,Nat.zero_testBit,rest,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_or]
    by_cases hn : n < 27
    · obtain ⟨i,t,w⟩ := part _ hn
      have eq (j) : (edges (r j)).testBit n = decide (j = i) :=
        Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq];exact ⟨w j,by rintro rfl; exact t⟩)
      rw [eq,eq,eq,decide_eq_true hn]
      fin_cases i <;> decide
    have off (j) : (edges (r j)).testBit n = false :=
      Bool.eq_false_iff.mpr fun k => hn ((edges_bit ..).mp k).1
    simp [off,hn]
  exact ⟨Nat.eq_of_testBit_eq (fun n => (result n).1),Nat.eq_of_testBit_eq (fun n => (result n).2)⟩

end TomarPencil.Board.Numbered
