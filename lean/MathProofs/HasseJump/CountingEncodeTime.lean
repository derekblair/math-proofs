import MathProofs.HasseJump.CountingEncode

/-! # Charging every bit test, division and digit in the binary writer

Only the position in the word is used as a unary input to a power
program. The shared natural leaf contributes its bit length to the cost.
-/

namespace HasseJump.CountingEncode
open HasseTreedepth Param Clique.Slots.Syntax

variable {M : CostModel}

private theorem position : PolyIn (fun z : ℕ × ℕ => csize z.2) budget := by
  refine (PolyIn.self.add (PolyIn.const 1)).mono fun z => ?_
  rw [csize_nat]
  exact Nat.succ_le_succ (Nat.le_add_left _ _)

private theorem arithmetic {f g : ℕ × ℕ → ℕ}
    (p : PolyIn (fun z => (f z).size) budget)
    (q : PolyIn (fun z => (g z).size) budget) :
    PolyIn (fun z => Op.cost (f z) (g z)) budget := by
  have width := (p.add q).add (PolyIn.const 1)
  exact (width.mul width).mono fun _ => (pow_two _).le

theorem cell_time : ∃ t, M.Runs cell t ∧ PolyIn t budget := by
  have pow : BitPT M fun i : ℕ => 2^i :=
    (BitPT.of_pts (PTS.const 2)).pow PTS.ident
  obtain ⟨v,power,hv⟩ := pow.1
  obtain ⟨a,first⟩ := M.fst (α := ℕ) (β := ℕ)
  obtain ⟨b,second⟩ := M.snd (α := ℕ) (β := ℕ)
  obtain ⟨c,two⟩ := M.const (α := ℕ × ℕ) (2 : ℕ)
  have pw := M.comp second power
  have flag := M.comp (M.pair pw first) M.le
  have quotient := M.comp (M.pair first pw) (M.arith .div)
  have digit := M.comp (M.pair quotient two) (M.arith .mod)
  have pa : PolyIn (fun z : ℕ × ℕ => z.1.size) budget :=
    PolyIn.self.mono fun _ => Nat.le_add_right _ _
  have pp : PolyIn (fun z : ℕ × ℕ => (2^z.2 : ℕ).size) budget :=
    PolyIn.comp (f := Prod.snd) pow.2 position
  have pq : PolyIn (fun z : ℕ × ℕ => (z.1 / 2^z.2).size) budget :=
    pa.mono fun _ => Nat.size_le_size (Nat.div_le_self _ _)
  have pt := (PolyIn.const b).add (PolyIn.comp (f := Prod.snd) hv position)
  have ft := (pt.add (PolyIn.const a)).add (arithmetic pp pa)
  have qt := ((PolyIn.const a).add pt).add (arithmetic pa pp)
  exact ⟨_,M.pair flag digit,
    ft.add ((qt.add (PolyIn.const c)).add
      (arithmetic (g := fun _ => 2) pq (PolyIn.const (2 : ℕ).size)))⟩

private theorem scan {t : ℕ × ℕ → ℕ} (pt : PolyIn t budget) :
    PolyIn (fun z : ℕ × ℕ =>
      ((List.range z.2).map fun i => t (z.1,i)).sum + (List.range z.2).length + 1) budget := by
  obtain ⟨c,e,h⟩ := pt
  have len : PolyIn (fun z : ℕ × ℕ => (List.range z.2).length) budget := by
    refine PolyIn.self.mono fun z => ?_
    rw [List.length_range]
    exact Nat.le_add_left _ _
  have each : PolyIn (fun z => c * (budget z + 1)^e) budget := ⟨c,e,fun _ => le_rfl⟩
  refine (((len.mul each).add len).add (PolyIn.const 1)).mono fun z => ?_
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply sum_map_le_of_mem
  intro i hi
  have le : budget (z.1,i) ≤ budget z :=
    Nat.add_le_add_left (List.mem_range.mp hi).le _
  exact (h _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ le) _))

theorem panel_time : Within M budget panel := by
  obtain ⟨t,run,pt⟩ := cell_time (M := M)
  obtain ⟨u,range,pu⟩ := PT.range (M := M)
  obtain ⟨a,first⟩ := M.fst (α := ℕ) (β := ℕ)
  obtain ⟨b,second⟩ := M.snd (α := ℕ) (β := ℕ)
  have prep := M.pair first (M.comp second range)
  have time := (PolyIn.const a).add
    ((PolyIn.const b).add (PolyIn.comp (f := Prod.snd) pu position))
  have len : PolyIn (fun z : ℕ × ℕ => z.2) budget :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have build := M.comp prep (M.map run)
  exact ⟨⟨_,build,time.add (scan pt)⟩,
    (((PolyIn.const 6).mul len).add (PolyIn.const 1)).mono panel_size⟩

/-- The bound holds on arbitrary pairs, including insufficient widths. -/
theorem write_time : Within M budget write := panel_time.post pts_collect

end HasseJump.CountingEncode
