import MathProofs.HasseTreedepth.WeftReduction

/-!
# The reduction from depth-two circuits to Clique in polynomial time
-/

namespace HasseTreedepth

namespace Param

open Finset

/-! ### The fields of the coded structures -/

section Fields

variable {M : CostModel}

/-- The data of a circuit is read from its code. -/
theorem Circuit.toData' : PTS M Circuit.toData := PTS.ident.recode fun _ => rfl

theorem Circuit.n' : PTS M fun C : Circuit => C.n := Circuit.toData'.fst'

theorem Circuit.gates' : PTS M fun C : Circuit => C.gates := Circuit.toData'.snd'

theorem GateKind.toNat' : PTS M GateKind.toNat := PTS.ident.recode fun _ => rfl

/-- The data of a gate is read from its code. -/
theorem Gate.toData' : PTS M Gate.toData := PTS.ident.recode fun _ => rfl

theorem Gate.kindToNat' : PTS M fun g : Gate => g.kind.toNat := Gate.toData'.fst'.comp GateKind.toNat'

theorem Gate.ins' : PTS M fun g : Gate => g.ins := Gate.toData'.snd'

theorem Lit.toData' : PTS M Lit.toData := PTS.ident.recode fun _ => rfl

theorem Lit.v' : PTS M fun l : Lit => l.v := Lit.toData'.fst'

theorem Lit.pos' : PTS M fun l : Lit => l.pos := Lit.toData'.snd'

theorem Big.toData' : PTS M Big.toData := PTS.ident.recode fun _ => rfl

theorem Big.pos' : PTS M fun b : Big => b.pos := Big.toData'.fst'

theorem Big.lits' : PTS M fun b : Big => b.lits := Big.toData'.snd'

theorem Leaf.toData' : PTS M Leaf.toData := PTS.ident.recode fun _ => rfl

theorem Leaf.isBig' : PTS M fun z : Leaf => z.isBig := Leaf.toData'.fst'

theorem Leaf.l' : PTS M fun z : Leaf => z.l := Leaf.toData'.snd'.fst'

theorem Leaf.g' : PTS M fun z : Leaf => z.g := Leaf.toData'.snd'.snd'

theorem Prof.toData' : PTS M Prof.toData := PTS.ident.recode fun _ => rfl

theorem Prof.cnf' : PTS M fun p : Prof => p.cnf := Prof.toData'.fst'.fst'

theorem Prof.dnf' : PTS M fun p : Prof => p.dnf := Prof.toData'.fst'.snd'

theorem Prof.pure' : PTS M fun p : Prof => p.pure := Prof.toData'.snd'

theorem GraphCode.toData' : PTS M GraphCode.toData := PTS.ident.recode fun _ => rfl

theorem NDesc.toData' : PTS M NDesc.toData := PTS.ident.recode fun _ => rfl

theorem NDesc.tag' : PTS M fun a : NDesc => a.tag := NDesc.toData'.fst'

theorem NDesc.c1' : PTS M fun a : NDesc => a.c1 := NDesc.toData'.snd'.fst'

theorem NDesc.c2' : PTS M fun a : NDesc => a.c2 := NDesc.toData'.snd'.snd'.fst'

theorem NDesc.c3' : PTS M fun a : NDesc => a.c3 := NDesc.toData'.snd'.snd'.snd'.fst'

theorem NDesc.c4' : PTS M fun a : NDesc => a.c4 := NDesc.toData'.snd'.snd'.snd'.snd'.fst'

theorem NDesc.c5' : PTS M fun a : NDesc => a.c5 := NDesc.toData'.snd'.snd'.snd'.snd'.snd'.fst'

theorem NDesc.c6' : PTS M fun a : NDesc => a.c6 := NDesc.toData'.snd'.snd'.snd'.snd'.snd'.snd'.fst'

theorem NDesc.c7' : PTS M fun a : NDesc => a.c7 := NDesc.toData'.snd'.snd'.snd'.snd'.snd'.snd'.snd'

end Fields

macro_rules | `(tactic| pts_ext) => `(tactic| apply Circuit.n')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Circuit.gates')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Gate.kindToNat')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Gate.ins')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Lit.v')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Lit.pos')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Big.pos')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Big.lits')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Leaf.isBig')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Leaf.l')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Leaf.g')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Prof.cnf')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Prof.dnf')
macro_rules | `(tactic| pts_ext) => `(tactic| apply Prof.pure')
macro_rules | `(tactic| pts_ext) => `(tactic| apply NDesc.tag')
macro_rules | `(tactic| pts_ext) => `(tactic| apply NDesc.c1')
macro_rules | `(tactic| pts_ext) => `(tactic| apply NDesc.c2')
macro_rules | `(tactic| pts_ext) => `(tactic| apply NDesc.c3')
macro_rules | `(tactic| pts_ext) => `(tactic| apply NDesc.c4')
macro_rules | `(tactic| pts_ext) => `(tactic| apply NDesc.c5')
macro_rules | `(tactic| pts_ext) => `(tactic| apply NDesc.c6')
macro_rules | `(tactic| pts_ext) => `(tactic| apply NDesc.c7')

/-! ### The largest number of inputs -/

section MaxIn

variable {M : CostModel}

/-- The maximum of a list of numbers, from the left and from the right. -/
theorem List.foldl_max_eq (a : ℕ) : ∀ (l : List ℕ), l.foldl max a = max a (l.foldr max 0)
  | [] => by simp
  | b :: l => by
    simp only [List.foldl_cons, List.foldr_cons, List.foldl_max_eq (max a b) l, max_assoc, max_comm b]

theorem List.foldr_max_eq_foldl (l : List ℕ) : l.foldr max 0 = l.foldl max 0 := by
  rw [List.foldl_max_eq, Nat.zero_max]

/-- Folding the maximum of a mapped list. -/
theorem List.foldl_max_map (f : Gate → ℕ) : ∀ (l : List Gate) (acc : ℕ),
    l.foldl (fun acc g => max acc (f g)) acc = (l.map f).foldl max acc
  | [], _ => rfl
  | g :: l, acc => by simp only [List.foldl_cons, List.map_cons, List.foldl_max_map f l]

/-- `maxIn` as a fold from the left. -/
theorem maxIn_eq_foldl (C : Circuit) :
    maxIn C = C.gates.foldl (fun acc g => max acc g.ins.length) 0 := by
  unfold maxIn
  rw [List.foldr_max_eq_foldl, ← List.foldl_max_map]

theorem pts_max : PTS M fun q : ℕ × ℕ => max q.1 q.2 :=
  (PTS.cond' (PTS.le' PTS.fst PTS.snd) PTS.snd PTS.fst).of_eq fun q => by
    rw [Nat.max_def]
    by_cases h : q.1 ≤ q.2 <;> simp [h]

/-- The size of a gate of a circuit is below the size of the circuit. -/
theorem csize_gate_le (C : Circuit) {g : Gate} (hg : g ∈ C.gates) : csize g ≤ csize C := by
  have h1 : csize g ≤ csize C.gates := csize_le_of_mem hg
  have h2 : csize C.gates ≤ csize (Circuit.toData C) := csize_snd_le (Circuit.toData C)
  exact h1.trans h2

theorem csize_gate_le' (C : Circuit) {i : ℕ} (hi : i < C.gates.length) :
    csize (C.gates.getD i Gate.dflt) ≤ csize C :=
  csize_gate_le C (List.mem_of_getD C.gates Gate.dflt hi)

theorem csize_ins_le (g : Gate) : g.ins.length ≤ csize g := by
  have h1 := length_le_csize g.ins
  have h2 : csize g.ins ≤ csize (Gate.toData g) := csize_snd_le (Gate.toData g)
  exact h1.trans h2

/-- The number of inputs of a gate of a circuit is below the size of the circuit. -/
theorem ins_length_le_csize (C : Circuit) {g : Gate} (hg : g ∈ C.gates) :
    g.ins.length ≤ csize C := (csize_ins_le g).trans (csize_gate_le C hg)

/-- **The largest number of inputs of a gate is computed in polynomial time.** -/
theorem pt_maxIn : PT M maxIn := by
  have hpair : PTS M fun q : Circuit × ℕ × Gate => (q.2.1, q.2.2.ins.length) :=
    PTS.snd.fst'.pair (PTS.length' (PTS.snd.snd'.comp Gate.ins'))
  obtain ⟨t, ht, htp⟩ := (hpair.comp pts_max).1
  obtain ⟨C', e, htp'⟩ := htp
  have hf : PT M fun q : Circuit × List Gate => q.2.foldl (fun acc g => max acc g.ins.length) 0 := by
    refine PT.foldl (P := fun q acc => acc ≤ csize q.2)
      (B := fun q => C' * (3 * csize q + 4) ^ e) 0 ht
      (fun q => ⟨Nat.zero_le _, fun g hg acc hacc => max_le hacc ?_⟩) ?_ ?_
    · exact (csize_ins_le g).trans (csize_le_of_mem hg)
    · intro q g hg acc hacc
      refine (htp' (q.1, acc, g)).trans ?_
      have h2 : csize g ≤ csize q.2 := csize_le_of_mem hg
      show C' * (csize (q.1, acc, g) + 1) ^ e ≤ C' * (3 * csize q + 4) ^ e
      refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ e)
      rw [csize_prod, csize_prod, csize_prod, csize_nat]
      omega
    · exact PolyIn.of_poly ((PolyBounded.const C').mul
        ((((PolyBounded.const 3).mul PolyBounded.id).add (PolyBounded.const 4)).pow e)) fun _ => le_rfl
  have hcg : PTS M fun C : Circuit => (C, C.gates) := PTS.ident.pair Circuit.gates'
  exact (hcg.1.comp hf hcg.2).of_eq maxIn_eq_foldl

end MaxIn

end Param

end HasseTreedepth
