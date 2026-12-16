import MathProofs.C10StrongClique.Ports.Branch
import MathProofs.C10StrongClique.Exchange

/-! If a selected exterior edge misses a matched pair at its support end,
the exterior end has to see one endpoint of that pair. Saturation and
eight-edge paths can force the choice. -/

namespace C10Profile.Contacts
open Ports Finset SimpleGraph

variable {n d : ℕ} {l : Rel n} {s : Data n} {x : P n}

/-- The indicated end of a pair, with a path code for the other end. -/
abbrev Claim (n : ℕ) := Fin (n+5) × Bool × ℕ

def dest (a : Claim n) := side a.1 a.2.1

def Forced (d : ℕ) (l : Rel n) (s : Data n) (x : P n) (a : Claim n) :=
  x = dest a ∨ (graph s.upper x (dest a) = false ∧
    Denied d l s x (side a.1 (!a.2.1)) a.2.2)

instance (a : Claim n) : Decidable (Forced d l s x a) := by unfold Forced; infer_instance

open scoped Classical

variable {V : Type} [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj]
  [DecidableRel H.Adj] {c : P n ↪ V} {z : V}

structure Context (G H : SimpleGraph V) [DecidableRel G.Adj] (c : P n ↪ V)
    (d : ℕ) (l : Rel n) (s : Data n) : Prop where
  model : Model G H c l (graph s.upper)
  sub : H ≤ G
  strong : StrongEdges G H
  free : Free G
  cap : ∀ v, G.degree v ≤ d
  small : SmallMatching H (n+5)

variable (ctx : Context G H c d l s)
include ctx

theorem contact (hz : z ∈ ext H c x) (i : Fin (n+5)) (hx : ∀ b,
    graph s.upper x (side i b) = false) : ∃ b, G.Adj z (c (side i b)) := by
  obtain ⟨h,oz⟩ := mem_filter.mp hz
  have e := (H.mem_neighborFinset _ _).mp h
  have m := ctx.model.pair i
  have ng (b) (h : G.Adj (c x) (c (side i b))) : False :=
    Bool.false_ne_true ((hx b).symm.trans (ctx.model.high _ _ h))
  rcases ctx.strong e m with a|a|a|a|a|a|a|a
  · exact (ng true (a.symm ▸ ctx.sub m)).elim
  · exact (ng false (a.symm ▸ (ctx.sub m).symm)).elim
  · exact (oz _ a).elim
  · exact (oz _ a).elim
  · exact (ng _ a).elim
  · exact (ng _ a).elim
  · exact ⟨false,a⟩
  · exact ⟨true,a⟩

theorem prohibited (hz : z ∈ ext H c x) {y : P n} {w : ℕ} (a : Denied d l s x y w) :
    ¬ G.Adj z (c y) := by
  intro zy
  obtain ⟨h,oz⟩ := mem_filter.mp hz
  have e := (H.mem_neighborFinset _ _).mp h
  exact path8 ctx.model ctx.free (a.2.resolve_left
    (slack ctx.model ctx.cap zy.symm (outside l y oz)).not_ge) oz (ctx.sub e).symm zy

omit ctx in
private theorem eitherSide : ∀ a b : Bool, b = a ∨ b = !a := by decide

theorem forced (hz : z ∈ ext H c x) {a : Claim n} (h : Forced d l s x a) :
    G.Adj z (c (dest a)) := by
  rcases h with eq|⟨no,r⟩
  · rw [← eq]
    exact (ctx.sub ((H.mem_neighborFinset _ _).mp (mem_filter.mp hz).1)).symm
  obtain ⟨b,hb⟩ := contact ctx hz a.1 (by
    intro b
    rcases eitherSide a.2.1 b with h|h
    · rw [h]; exact no
    · rw [h]; exact r.1)
  rcases eitherSide a.2.1 b with h|h
  · rw [h] at hb; exact hb
  · rw [h] at hb; exact (prohibited ctx hz r hb).elim

theorem capacity {a : Claim n} (f : Forced d l s x a) :
    (ext H c x).card ≤ d - (row l (dest a)).card := by
  classical
  have sub : ext H c x ⊆ G.neighborFinset (c (dest a)) \ (row l (dest a)).map c := by
    intro v hv
    exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr (forced ctx hv f).symm,
      outside l _ (mem_filter.mp hv).2⟩
  have b := card_le_card sub
  rw [card_sdiff_of_subset (fits ctx.model _),card_map,card_neighborFinset_eq_degree] at b
  exact b.trans (Nat.sub_le_sub_right (ctx.cap _) _)

end C10Profile.Contacts
