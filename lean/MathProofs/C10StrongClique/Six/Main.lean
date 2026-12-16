import MathProofs.C10StrongClique.Six.Cover
import MathProofs.C10StrongClique.Six.Pieces
import MathProofs.C10StrongClique.Compression

/-! Upper bounds for matching number five at caps six and seven. -/

namespace C10Profile.Six
open Finset SimpleGraph Common

variable {V : Type} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem no_cover_seven (e : Example G H 7) (cover : Cover H 5) : False := by
  classical
  obtain ⟨R,n,h⟩ := cover
  obtain ⟨D,b,eq⟩ := allocation (a := 0) R h e.sub e.cap (by rw [n,e.count])
  let K := G.induce (R : Set V)
  change K.edgeFinset.card + ∑ v, D v ≤ 0 at b
  have all (v : R) : 7 ≤ (ext H R v).card := by
    have t := single_le_sum (f := D) (fun _ _ => Nat.zero_le _) (mem_univ v)
    have l : K.degree v ≤ K.edgeFinset.card := by
      rw [← card_incidenceFinset_eq_degree]
      exact card_le_card (K.incidenceFinset_subset _)
    have m : (ext H R v).card + K.degree v + D v = 7 := eq v
    omega
  obtain ⟨p,hp⟩ := pick n.ge
  have hi (i) := all ⟨_,hp i⟩
  have mid (i) : 5 ≤ (ext H R (p i)).card := (by decide : 5 ≤ 7).trans (hi _)
  have ne (i j : Fin 5) (h : i ≠ j) : p i ≠ p j := fun t => h (p.injective t)
  have pair (i j : Fin 5) (h : i ≠ j) : 4 ≤ (shared G R (p i) (p j)).card :=
    many e.sub e.strong e.free (ne i j h) (gap e (hi i) (hp j)) (hi _) (hi _)
  have three' (i j : Fin 5) (h : i ≠ j) := (by decide : 3 ≤ 4).trans (pair i j h)
  exact arrange e (hp 0) (hp 1) (hp 2) (hp 3) (hp 4)
    (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
    (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
    (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide))
    (ne _ _ (by decide)) (by decide) (hi _) (hi _) (hi _) (mid _) (mid _)
    (pair _ _ (by decide)) (three' _ _ (by decide)) (three' _ _ (by decide))
    (three' _ _ (by decide)) (three' _ _ (by decide))

theorem five_pairs {d : ℕ} (caps : d = 6 ∨ d = 7) (o : Obstruction d 5) : False := by
  classical
  obtain ⟨V,_,G,H,_,_,c,m,sub,strong,free,cap,count,_⟩ := o
  have e : Example G H d := ⟨caps,sub,strong,free,cap,by
    rw [count]; rcases caps with rfl|rfl <;> decide⟩
  have C := cover e m.small
  rcases caps with rfl|rfl
  · exact no_cover e C
  · exact no_cover_seven e C

end C10Profile.Six
