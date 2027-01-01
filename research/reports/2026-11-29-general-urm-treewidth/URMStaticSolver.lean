import URMStaticScan

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static
open URMChoice URMTreewidth URMUnrank Finset

structure Machine (V : Type) (n m : ℕ) where
  length : ℕ
  code : Code V n m length
  pin : Pin V n m length

variable {V : Type} {n m t : ℕ}

def Machine.eval (c : Machine V n m) (p : Ports V n) := answer p c.code c.pin

variable [LinearOrder V] [Fintype V] {G : SimpleGraph V} {td : NiceTD V}

/-- A program with numbered registers for a fixed nice tree. The
bound charges all value gates and counts sequential register visits
separately. It excludes assembly and conversion to input ports. -/
theorem machine_exists (h : td.SubtreeValid G t) (B : ℕ) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let L := td.nodeCount * perNode (t+1) n m
    ∃ c : Machine V n m, c.length ≤ L ∧
      (∀ p, (c.eval p).result.gates ≤ L ∧ (c.eval p).visits ≤ L*L) ∧
      ∀ a : Input V, (∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) →
        readCell (c.eval (ports a n)).result.value = packed a t td := by
  intro m n L
  obtain ⟨j,S,hj,le,has⟩ := build_output n t td
  obtain ⟨k,c,size,price,allTerms⟩ := lower hj
  obtain ⟨i,same⟩ := allTerms _ has
  have len : k ≤ L := size.trans le
  refine ⟨⟨k,c,i⟩,len,?_,?_⟩
  · intro p
    have read := answer_spec p c i
    exact ⟨read.2.1.le.trans ((price p).le.trans le),
      read.2.2.trans (Nat.mul_le_mul len len)⟩
  · intro a hw
    have eq := (answer_spec (ports a n) c i).1.trans (same (ports a n))
    exact (congrArg readCell eq).trans (network_result a h B hw)

/-- Only the masks change in an indexing call. The score filter and
the field sum here are postprocessing outside the machine. -/
def query (td : NiceTD V) (c : Machine V n td.introEdges.card) (a : Input V)
    (w : ℤ) (size : Option ℕ) (Q D : Finset (Sym2 V)) : ℕ :=
  let b := restrictInput a Q D
  if b.required ⊆ td.introEdges then
    match readCell (c.eval (ports b n)).result.value with
    | none => 0
    | some v => if v.1 = w then Radix.read td.introEdges.card v.2 size else 0
  else 0

theorem query_eq {B : ℕ} (c : Machine V n td.introEdges.card)
    (ok : ∀ a : Input V, (∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) →
      readCell (c.eval (ports a n)).result.value = packed a t td)
    (a : Input V) (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B)
    (w : ℤ) (size : Option ℕ) :
    query td c a w size = Radix.count a t td w size := by
  funext Q D
  have eq := ok (restrictInput a Q D) hw
  dsimp only [query,Radix.count]
  rw [eq] <;> rfl

theorem machine_indices (h : td.RootValid G t) (B : ℕ) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let L := td.nodeCount * perNode (t+1) n m
    ∃ c : Machine V n m, c.length ≤ L ∧
      (∀ p, (c.eval p).result.gates ≤ L ∧ (c.eval p).visits ≤ L*L) ∧
      ∀ a : Input V, (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet →
        (∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) →
        ∀ v, readCell (c.eval (ports a n)).result.value = some v →
        ∀ (size : Option ℕ) (es : List (Sym2 V)) (Q D : Finset (Sym2 V)),
        D ⊆ Q ∪ es.toFinset →
          let f := query td c a v.1 size
          let S := bySize (uniqueAt G a v.1) size
          Set.BijOn (unrank f es Q D) ↑(range (f Q D)) ↑(fiber S Q D) ∧
          (∀ i < f Q D, indexOf f es Q D (unrank f es Q D i) = i) ∧
          ∀ M ∈ fiber S Q D, indexOf f es Q D M < f Q D ∧
            unrank f es Q D (indexOf f es Q D M) = M := by
  intro m n L
  obtain ⟨c,len,cost,ok⟩ := machine_exists h.1 B
  refine ⟨c,len,cost,?_⟩
  intro a req hw v hv size es Q D cover
  rw [query_eq c ok a hw v.1 size]
  exact Radix.indices h req ((ok a hw).symm.trans hv) size es Q D cover

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.machine_exists
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.query_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.machine_indices
