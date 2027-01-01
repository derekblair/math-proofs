import MathProofs.Erdos151.RamseyOmissions

/-! The four possible inventories of a short saturated layer, up to
renaming marks. All pairs away from w occur except those explicitly
omitted. Every nonsingleton has multiplicity one. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {w a b : Fin 6}

def Frozen.oneSmall (L : Fin 34 → Finset (Fin 6)) (i : Fin 6) :=
  (group L i).card = 3 ∧ ∀ j, j ≠ i → (group L j).card = 4

theorem ShortRows.only_small (h : ShortRows L) (p : (group L a).card = 3) : oneSmall L a := by
  refine ⟨p,?_⟩
  intro b ne
  have := h.private_pair ne
  have := (h.2.1 b).2
  have := h.2.2.2.1
  omega

/-- The first case has 44 incidences and the other three have 45.
The triple, if present, replaces the two pairs through a. -/
inductive Frozen.Four (L : Fin 34 → Finset (Fin 6)) (w : Fin 6) : Prop where
  | missing (a b : Fin 6) (d : a ≠ w) (f : b ≠ w) (e : a ≠ b)
      (p : ∀ i, (group L i).card = 4)
      (sp : spokesAt L w = {{w,a}}) (gap : omitted L w = {{a,b}}) (tr : triples L = ∅)
  | fork (a b : Fin 6) (d : a ≠ w) (f : b ≠ w) (e : a ≠ b)
      (p : oneSmall L w)
      (sp : spokesAt L w = {{w,a},{w,b}}) (gap : omitted L w = {{a,b}}) (tr : triples L = ∅)
  | complete (a : Fin 6) (d : a ≠ w) (p : oneSmall L a)
      (sp : spokesAt L w = {{w,a}}) (gap : omitted L w = ∅) (tr : triples L = ∅)
  | triple (a : Fin 6) (T : Finset (Fin 6)) (d : a ≠ w) (off : w ∉ T)
      (three : T.card = 3) (u : a ∈ T) (p : ∀ i, (group L i).card = 4)
      (sp : spokesAt L w = {{w,a}}) (gap : omitted L w = fan T a) (tr : triples L = {T})

theorem Frozen.Short.four (h : Short A L w) : Four L w := by
  have p := h.data.2.2.2.1
  have s := h.data.2.2.1
  have t := h.count_triples
  have n := h.count_row w
  rw [h.five] at n
  have g := h.data.2.1 w
  have j := h.count_omitted
  by_cases few : (group L w).card = 3
  · obtain ⟨u,v,d,r⟩ := card_eq_two.mp (show (spokesAt L w).card = 2 by omega)
    have um : u ∈ spokesAt L w := by rw [r]; simp
    have vm : v ∈ spokesAt L w := by rw [r]; simp
    obtain ⟨a,e,rfl⟩ := h.spoke um
    obtain ⟨b,f,rfl⟩ := h.spoke vm
    have ne : a ≠ b := by rintro rfl; exact d rfl
    have small := h.data.only_small few
    have lt : (once L).card ≠ 24 := fun sz => by have := h.private_full sz w; omega
    exact .fork a b e f ne small r
      (one_gap (by omega) ne (h.partner e um (small.2 a e)) (h.partner f vm (small.2 b f)))
      (card_eq_zero.mp (by omega))
  obtain ⟨u,r⟩ := card_eq_one.mp (show (spokesAt L w).card = 1 by omega)
  have um : u ∈ spokesAt L w := by rw [r]; simp
  obtain ⟨a,e,rfl⟩ := h.spoke um
  by_cases full : (once L).card = 24
  · have all := h.private_full full
    by_cases no : (triples L).card = 0
    · obtain ⟨m,l,v⟩ := h.partner e um (all a)
      obtain ⟨off,two⟩ := mem_pairsOff.mp (mem_sdiff.mp l).1
      obtain ⟨b,i⟩ := card_eq_one.mp (show (m.erase a).card = 1 by rw [card_erase_of_mem v,two])
      have bmem : b ∈ m.erase a := by rw [i]; simp
      obtain ⟨ab,u⟩ := mem_erase.mp bmem
      exact .missing a b e (fun h => off (h ▸ u)) ab.symm all r
        (one_gap (by omega) ab.symm ⟨m,l,v⟩ ⟨m,l,u⟩) (card_eq_zero.mp no)
    obtain ⟨T,q⟩ := card_eq_one.mp (show (triples L).card = 1 by omega)
    have m : T ∈ triples L := by rw [q]; simp
    obtain ⟨inside,gap⟩ := h.triple_fan m all (by omega) e um
    exact .triple a T e (h.triple_off m) (mem_filter.mp m).2 inside all r gap q
  · have empty : omitted L w = ∅ := card_eq_zero.mp (by omega)
    have notfull : (group L a).card ≠ 4 := by
      intro eq
      obtain ⟨m,v,_⟩ := h.partner e um eq
      rw [empty] at v
      exact notMem_empty _ v
    have := h.data.2.1 a
    exact .complete a e (h.data.only_small (by omega)) r empty (card_eq_zero.mp (by omega))

end Erdos151
