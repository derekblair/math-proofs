import MathProofs.Erdos151.RamseySevenCutMass
import MathProofs.Erdos151.RamseyForkContacts

/-! At excess seven every triple has degree six. Record the
extremal deletions in both alternatives, including every positive
vertex that misses the triples at 127 edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point}

theorem Fork.half_cap (f : Fork A L x) (v : Point) :
    mass A univ + 2 * spare A L v ≤ 258 := by
  obtain ⟨a,i,b,j,e⟩ := f.isolated_edge
  have bound {w} (k : w ∈ outsideFork L x) (edge : A.Adj w v) :
      mass A univ + 2 * spare A L v ≤ 258 := by
    have m : v ∈ neighborsIn A univ w := mem_neighbors.mpr ⟨mem_univ _,edge⟩
    have := single_le_sum (f := spare A L) (fun _ _ => Nat.zero_le _) m
    have := f.half_spare k
    omega
  by_cases zero : spare A L v = 0
  · have := f.half_spare i
    omega
  exact (f.spend i j e (Nat.pos_of_ne_zero zero)).elim (bound i) (bound j)

theorem Seven127.no_spare (p : Seven127 A L) (big : 2 ≤ (L x).card)
    (miss : ¬ (neighborsIn A (triples L) x).Nonempty) (i : y ∈ triples L) :
    spare A L y = 0 := by
  obtain ⟨own,all⟩ := p.exhaust big miss
  by_cases eq : y = x
  · subst y
    have := mem_triple.mp i
    omega
  by_contra pos
  exact miss ⟨y,mem_neighbors.mpr ⟨i,all y eq (Nat.pos_of_ne_zero pos)⟩⟩

def SevenCuts (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  (∀ y ∈ triples L, (neighborsIn A univ y).card = 6) ∧
  ((∃ x, Fork A L x ∧ (∀ v, mass A univ + 2 * spare A L v ≤ 258) ∧
      ∀ y ∈ outsideFork L x, (dual A univ y).card = 27 ∧ mass A (dual A univ y) = 166) ∨
   (mass A univ = 254 ∧ (∃ z, 2 ≤ (L z).card ∧ ¬ (neighborsIn A (triples L) z).Nonempty) ∧
     ∀ x, 2 ≤ (L x).card → ¬ (neighborsIn A (triples L) x).Nonempty →
       ((L x).card = 2 ∧ (dual A univ x).card = 26 ∧ mass A (dual A univ x) = 148) ∨
       ((L x).card = 3 ∧ (dual A univ x).card = 27 ∧ mass A (dual A univ x) = 166)))

set_option synthInstance.maxSize 2048 in
theorem seven_cuts {X : Point → Finset Point}
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (lo : 254 ≤ mass g.graph univ) (hi : mass g.graph univ ≤ 260)
    (floor : 39 ≤ ∑ z, (L z).card)
    (excess : (∑ z, (L z).card) + 2*(blank L).card + (once L).card = 75) :
    SevenCuts g.graph L := by
  have h := of_layer g ok
  obtain ⟨size,small⟩ := seven_triples h lo hi excess
  have six (y) (i : y ∈ triples L) (zero : spare g.graph L y = 0) :
      (neighborsIn g.graph univ y).card = 6 := by
    rw [spare,if_pos i] at zero
    have := h.degree y
    have := mem_triple.mp i
    omega
  by_cases hit : ∀ z, 2 ≤ (L z).card → (neighborsIn g.graph (triples L) z).Nonempty
  · obtain ⟨x,f⟩ := (split_seven ok g size floor hit).fork
    exact ⟨fun y i => six y i (f.no_spare i),
      .inl ⟨x,f,f.half_cap,fun _ i => f.end_cut i⟩⟩
  have edge : mass g.graph univ = 254 := by
    obtain ⟨_,even⟩ := mass_even g.graph univ
    by_contra ne
    exact hit (seven_dense h (by omega) hi excess).2
  have p : Seven127 g.graph L := ⟨h,edge,size,small⟩
  obtain ⟨z,fail⟩ := not_forall.mp hit
  have big : 2 ≤ (L z).card := by
    by_contra no
    exact fail (fun i => (no i).elim)
  have miss : ¬ (neighborsIn g.graph (triples L) z).Nonempty := fun i => fail (fun _ => i)
  exact ⟨fun y i => six y i (p.no_spare big miss i),
    .inr ⟨edge,⟨z,big,miss⟩,fun _ b n => p.miss_cut b n⟩⟩

end Erdos151.MarkSums.TripleBlocks
