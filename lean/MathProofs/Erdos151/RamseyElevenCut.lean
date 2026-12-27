import MathProofs.Erdos151.RamseySquareCut
import MathProofs.Erdos151.RamseySharedCut

/-! The tight budget and s ≤ 46 exclude two short rows. Orient
the repeated pair with its short row first. Equality forces the
full eleven vertices, nine edges and a restoration with 83 edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {X : Point → Finset Point} {L : Point → Label} {x a b : Point}

def ElevenCut (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  ∃ x a b, MissedPair A L x a b ∧ ∃ r s : Fin 6, r ≠ s ∧
    (∀ d ∈ twice L, d ≠ x → L d = {r,s}) ∧ ¬ OnSide {r,s} (L b) ∧
    (row L r).card = 7 ∧ (row L s).card = 8 ∧ (row L r ∪ row L s).card = 11 ∧
    mass A (row L r ∪ row L s) = 18

set_option synthInstance.maxSize 2048 in
theorem MissedPair.eleven (ok : layerTest 9 6 30 118 134 X L false = true)
    (g : ResidualGraph 118 134 X) (p : MissedPair g.graph L x a b)
    (m : mass g.graph univ = 254) (high : (∑ z, (L z).card) ≤ 46)
    (tight : 306 ≤ mass g.graph univ + (∑ z, (L z).card) + (blank L).card) :
    (∑ z, (L z).card) = 46 ∧ ElevenCut g.graph L := by
  obtain ⟨P,two,inside,dis,same⟩ := p.copies
  obtain ⟨r,s,ne,eq⟩ := card_eq_two.mp two
  subst P
  have many := p.shared inside same
  have one : 8 ≤ (row L r).card ∨ 8 ≤ (row L s).card := by
    by_contra! small
    obtain ⟨ten,few,low⟩ := ten_cut ok g ne (by omega) (by omega) many
    have cost := exact_row_cost (of_layer g ok) tight r s
    dsimp only at cost
    omega
  have oriented : ∃ u v : Fin 6, u ≠ v ∧ ({u,v} : Label) = {r,s} ∧ 8 ≤ (row L v).card := by
    rcases one with h|h
    · exact ⟨s,r,ne.symm,pair_comm _ _,h⟩
    exact ⟨r,s,ne,rfl,h⟩
  obtain ⟨u,v,diff,e,long⟩ := oriented
  have rev : ({v,u} : Label) = {r,s} := (pair_comm _ _).trans e
  obtain ⟨short,cross⟩ := p.long_row diff.symm (by rwa [rev]) (by rwa [rev]) long
  rw [pair_comm v u] at cross
  have copies : ∀ d ∈ twice L, d ≠ x → L d = {u,v} := fun d i j => (same d i j).trans e.symm
  have shared := p.shared (r := u) (s := v) (by rwa [e]) copies
  obtain ⟨edges,order⟩ := p.crossed_mass copies cross shared short
  have := short_restoration ok g tight diff short
  have := p.data.rows.thin.cap _ (subset_univ _) (p.data.rows.row_ind v)
  have := card_union_add_card_inter (row L u) (row L v)
  exact ⟨by omega,x,a,b,p,u,v,diff,copies,cross,by omega,by omega,by omega,by omega⟩

end Erdos151.MarkSums.TripleBlocks
