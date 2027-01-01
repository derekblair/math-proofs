import MathProofs.DyadicRank.StoredBodyFrame

/-! Independence of the result words from the initial bank. Equality
of weighted pins alone would give no information at a zero weight.
Use the deposit theorem with an auxiliary unit multiplier. -/
noncomputable section
namespace DyadicRank.StoredBody
open StoredBit StoredLift
open StoredBit.Stream (field cursor)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {q p n w : ℕ} {b d : Bank}

theorem position_onto {i : ℕ} (hi : i < (p+2)*n+1) :
    ∃ j : Request p n, position j = i := by
  cases i with
  | zero => exact ⟨none,rfl⟩
  | succ i =>
    have h := Nat.lt_of_succ_lt_succ hi
    have hn : 0 < n := Nat.pos_of_ne_zero fun e => by simp [e] at h
    let k : Fin (p+2) := ⟨i/n,(Nat.div_lt_iff_lt_mul hn).mpr h⟩
    let x : Fin n := ⟨i%n,Nat.mod_lt _ hn⟩
    refine ⟨some (StoredWalk.unnumber p k,x),?_⟩
    simp only [position,offset,key,number_at,k,x,Nat.div_add_mod']

theorem packed_eq [NeZero q] (hq : q < 2^w) (y : ZMod q × Updates q)
    (h : bounded p n y.2) (hb : ((p+2)*n+1)*w ≤ b.size)
    (hd : ((p+2)*n+1)*w ≤ d.size) {i : ℕ} (hi : i < (p+2)*n+1) :
    field q w (pack w p n y b).1 i = field q w (pack w p n y d).1 i := by
  let v : Weight q := fun _ => 1
  obtain ⟨_,_,h₀,h₁⟩ := pack_spec hq v y h hb
  obtain ⟨_,_,h₂,h₃⟩ := pack_spec hq v y h hd
  obtain ⟨j,rfl⟩ := position_onto hi
  cases j with
  | none => exact h₀.trans h₂.symm
  | some j => simpa only [v,one_mul,position] using (h₁ j).trans (h₃ j).symm

theorem finish_eq [NeZero q] (c : Plan q) (v : Weight q) (h : supplied c)
    (hq : q < 2^w) (hc : cursor (c.body ++ blank c) < 2^w)
    (hb : cursor (c.body ++ blank c)*w ≤ b.size)
    (hd : cursor (c.body ++ blank c)*w ≤ d.size)
    {i : ℕ} (hi : i < (c.p+2)*c.n+1) :
    field q w (finish c v b w).1 i = field q w (finish c v d w).1 i := by
  obtain ⟨ha,_,hs,_⟩ := StoredReuse.Machine.run_spec (schedule c v) b hq (fits c h v) hc hb
  obtain ⟨ha',_,hs',_⟩ := StoredReuse.Machine.run_spec (schedule c v) d hq (fits c h v) hc hd
  have ht : (schedule c v).inputs.map
      (StoredReuse.Machine.reply c.body c.out (requests c)) =
      (partitions c.p).map (answer c v) := by
    simp only [schedule,List.map_map]
    rfl
  have hu := (combined c v (partitions c.p) (fun _ hx => hx)).1
  have hr := Nat.mul_le_mul_right w (site_room c)
  have hh := packed_eq hq (combine c v (partitions c.p) ((partitions c.p).map (answer c v)))
    hu ((hr.trans hb).trans_eq hs.symm) ((hr.trans hd).trans_eq hs'.symm) hi
  simp only [finish,ha.trans ht,ha'.trans ht]
  exact hh

end DyadicRank.StoredBody
