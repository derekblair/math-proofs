import URMDenseStream

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense
open Routing Assembly Sequential URMTreewidth KeyBits URMUnrank
variable {m : ℕ}

def answer (n g : ℕ) (x : Streams m) :=
  guarded n m x.steps g x.tape x.input

def walk (n g : ℕ) (x : Streams m) (k : Bus (m+1)) : Maps m :=
  maps n m x.steps x.tape (Sequential.pull g x.input).rest k (List.finRange m) x.force x.permit

variable {V : Type} [LinearOrder V] [Fintype V] {t w : ℕ} {td : NiceTD V} {G : SimpleGraph V}

/-- Use the actual tape and masks produced by the shared layout.
Only the two additional masks require subset hypotheses. -/
theorem solver (valid : td.RootValid G t) (p : BitField (Sym2 V) w) (B : ℕ)
    (a : Input V) (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B)
    (Q D : Finset (Sym2 V)) :
    let E := td.introEdges
    let m := E.card
    let n := Nat.log 2 m + 1 + B
    let g := (outside E).card
    let x := (encoded p t B td a Q D).value
    let y := (answer n g x).out.value
    (y.live = false ↔ ∀ u, ¬ (uniqueAt G a u).Nonempty) ∧
    (y.live = true →
      let u := score n y.data.objective
      (uniqueAt G a u).Nonempty ∧ (∀ v, (uniqueAt G a v).Nonempty → v ≤ u) ∧
      (∀ i : Fin (m+1), number (m+1) (fieldBits m y.data.residue i) =
        ((uniqueAt G a u).filter (fun M => M.card = i.val)).card) ∧
      ∀ k : Option ℕ, Q ⊆ E → D ⊆ E →
        InverseOn (numbering E) (walk n g x (sizeBits m k)).project
          (fiber (bySize (uniqueAt G a u) k) Q D)) := by
  intro E m n g x y
  unfold y x
  rw [encoded_spec]
  obtain ⟨no,yes⟩ := checked_program valid B a hw
  refine ⟨no,fun live => ?_⟩
  obtain ⟨feas,top,fields,inv⟩ := yes live
  exact ⟨feas,top,fields,fun k q d => inv k Q D q d⟩

theorem walk_cost (p : BitField (Sym2 V) w) (t B : ℕ) (td : NiceTD V)
    (a : Input V) (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1)) :
    let E := td.introEdges
    let m := E.card
    let n := Nat.log 2 m + 1 + B
    let x := (encoded p t B td a Q D).value
    let z := walk n (outside E).card x k
    (∀ i, Costs n m x.steps m 9 (z.unrank i)) ∧
    (∀ M, Costs n m x.steps m 6 (z.rank M)) := by
  intro E m n x z
  let f := numbering E
  obtain ⟨_,_,_,_,_,lo,hi⟩ := program_cost t B td f a k (List.finRange m)
    (flags f Q) (flags f D)
  unfold z x
  simp only [encoded_spec,expected,walk,bank_suffix]
  simpa only [List.length_finRange] using And.intro lo hi

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.solver
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Dense.walk_cost
