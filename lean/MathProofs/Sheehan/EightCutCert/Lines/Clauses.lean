import MathProofs.Sheehan.EightCutCert.ModelReduction

/-!
# Original clauses for the unrestricted eight-cut theorem

The common tags are the block, triple and pair clauses of the support
proof. The matching restriction is excluded. An exchange tag checks two
completions on the same partition, with unequal profile bits. Its clause
offers one two-cover alternative and four singleton permissions.
-/

namespace Sheehan.EightCutCert.Lines

open Finset

private def checkCell (M : PerfMatch 8) (ι κ : Block) (L K : PerfMatch 4)
    (e f : PortPair) : Bool :=
  decide ((∀ k, M.mate (ι k) = ι (L.mate k)) ∧
    (∀ k, M.mate (κ k) = κ (K.mate k)) ∧
    (∀ a b, ι a ≠ κ b) ∧
    (∀ v, (∃ a, ι a = v) ∨ ∃ b, κ b = v) ∧
    L.pairs.image (Sym2.map ι) = {e, f} ∧ e ≠ f)

private theorem cell_sound {M : PerfMatch 8} {ι κ : Block} {L K : PerfMatch 4}
    {e f : PortPair} (hc : checkCell M ι κ L K e f = true) : Cell M ι κ L K e f := by
  unfold checkCell at hc
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := of_decide_eq_true hc
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

/-- All table accesses have bounded indices. Each side of the comparison
uses its own completion and two distinguished edges. -/
structure Comparison where
  b : Fin 70
  d : Fin 70
  i : Fin 3
  j : Fin 3
  l : Fin 3
  k : Fin 3
  m : Fin 105
  n : Fin 105
  e : Fin 28
  f : Fin 28
  g : Fin 28
  h : Fin 28

private def label (a : Fin 28) := pair28Sym2 a.val a.isLt
private def emb (b : Fin 70) := blockEmb b.val b.isLt

def Comparison.check (t : Comparison) (r : Nat) : Bool :=
  rowBit r t.m != rowBit r t.n &&
  fin4Match t.j != fin4Match t.i && fin4Match t.j != fin4Match t.l &&
  checkCell (match105 t.m) (emb t.b) (emb t.d) (fin4Match t.i) (fin4Match t.k)
    (label t.e) (label t.f) &&
  checkCell (match105 t.n) (emb t.b) (emb t.d) (fin4Match t.l) (fin4Match t.k)
    (label t.g) (label t.h)

def Comparison.literals (t : Comparison) (side : Bool) : List Nat :=
  if side then [posPX t.b t.j, posU t.e, posU t.f, posU t.g, posU t.h]
  else [posPY t.b t.j, negU t.e, negU t.f, negU t.g, negU t.h]

private theorem comparison (t : Comparison) (r : Nat) (u : PortPair → Bool)
    (side : Bool) (two : Supports) (hc : t.check r = true)
    (hr : ExchangeRule (fun M => rowBit r (equivMatch105.symm M).val) u side two) :
    (∃ μ, μ ≠ fin4Match t.j ∧ two (emb t.b) μ = true) ∨
    u (label t.e) = side ∨ u (label t.f) = side ∨
    u (label t.g) = side ∨ u (label t.h) = side := by
  simp only [Comparison.check, Bool.and_eq_true, bne_iff_ne] at hc
  obtain ⟨⟨⟨⟨hne,hj⟩,hl⟩,hm⟩,hn⟩ := hc
  by_contra! h
  have heq := hr (cell_sound hm) (cell_sound hn) (fin4Match t.j) hj hl
    (fun μ hs => by
      by_contra hu
      exact h.1 μ hu hs)
    h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  change rowBit r (equivMatch105.symm (equivMatch105 t.m)).val =
    rowBit r (equivMatch105.symm (equivMatch105 t.n)).val at heq
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at heq
  exact hne heq

inductive Tag
  | common (tag : OrigTag)
  | line (side : Bool) (t : Comparison)

def clause (rx ry : Nat) : Tag → Option (List Nat)
  | .common (.noPM _) => none
  | .common tag => origClause rx ry tag
  | .line side t =>
    if t.check (if side then rx else ry) then some (t.literals side) else none

theorem clause_sound {rx ry : Nat} (v : Valid448Row rx ry .exchange)
    {tag : Tag} {cl : List Nat} (hc : clause rx ry tag = some cl) :
    evalClause (toValuation v) cl = true := by
  cases tag with
  | common tag =>
    apply origClause_sound_for (tag := tag) v
    · rintro i rfl
      cases hc
    · cases tag <;> first | exact hc | cases hc
  | line side t =>
    change (if t.check (if side then rx else ry) then some (t.literals side) else none) = some cl at hc
    by_cases h : t.check (if side then rx else ry) = true
    · rw [ite_eq_left h] at hc
      cases hc
      cases side
      · have hd := comparison t ry v.u false v.twoCovY h v.extra.2
        simp only [Comparison.literals, Bool.false_eq_true, ↓reduceIte, evalClause,
          evalLit_posPY v t.b.isLt t.j.isLt, evalLit_negU v t.e.isLt, evalLit_negU v t.f.isLt,
          evalLit_negU v t.g.isLt, evalLit_negU v t.h.isLt, Bool.or_false,
          Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
        exact hd
      · have hd := comparison t rx v.u true v.twoCovX h v.extra.1
        simp only [Comparison.literals, ↓reduceIte, evalClause,
          evalLit_posPX v t.b.isLt t.j.isLt, evalLit_posU v t.e.isLt, evalLit_posU v t.f.isLt,
          evalLit_posU v t.g.isLt, evalLit_posU v t.h.isLt, Bool.or_false,
          Bool.or_eq_true, decide_eq_true_eq]
        exact hd
    · rw [ite_eq_right h] at hc
      cases hc

def check (rx ry : Nat) (db : Oct4 (List Nat)) : Nat → List Tag → Bool
  | _, [] => true
  | n, t :: ts => (clause rx ry t == some (get4 db n)) && check rx ry db (n+1) ts

theorem check_sound {rx ry : Nat} (v : Valid448Row rx ry .exchange)
    {db : Oct4 (List Nat)} : ∀ (n : Nat) (ts : List Tag),
      (∀ i, i < n → evalClause (toValuation v) (get4 db i) = true) →
      check rx ry db n ts = true →
      ∀ i, i < n + ts.length → evalClause (toValuation v) (get4 db i) = true
  | n, [], prev, _, i, hi => prev i (by simpa using hi)
  | n, t :: ts, prev, hc, i, hi => by
    simp only [check, Bool.and_eq_true, beq_iff_eq] at hc
    have hnext : ∀ j, j < n+1 → evalClause (toValuation v) (get4 db j) = true := by
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact prev _ h
      · exact clause_sound v hc.1
    exact check_sound v (n+1) ts hnext hc.2 i (by simp only [List.length_cons] at hi; omega)

end Sheehan.EightCutCert.Lines
