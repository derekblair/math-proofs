import URMRoutingInverse

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
open URMTreewidth URMUnrank

/-- The original optimum bus is an internal wire. The input includes
the size selectors, the two masks and the position or matching. -/
def indexing (n m r : ℕ) (z : Bus (tapeBits n m r)) (x : Bus (spanBits (2+(n+1)) m))
    (k : Bus (m+1)) (es : List (Fin m)) (q d : Bus m) : Indexer m :=
  let y := evalBits n m r z x
  navigate y.gates (probe n m r z x y.value.data.objective k) es q d

def mapPrice (n m r len extra : ℕ) :=
  price n m r + len * (probePrice n m r + 6*m + extra*(m+1))

theorem indexing_gates (n m r : ℕ) (z : Bus (tapeBits n m r))
    (x : Bus (spanBits (2+(n+1)) m)) (k : Bus (m+1)) (es : List (Fin m)) (q d : Bus m) :
    let u := indexing n m r z x k es q d
    (∀ i, (u.down i).gates = mapPrice n m r es.length 9) ∧
    (∀ M, (u.up M).gates = mapPrice n m r es.length 6) := by
  intro u
  let y := evalBits n m r z x
  have cost := probe_gates n m r z x y.value.data.objective k
  constructor
  · intro i
    exact congrArg₂ Nat.add (evalBits_gates n m r z x) (descend_gates cost es q d i)
  · intro M
    exact congrArg₂ Nat.add (evalBits_gates n m r z x) (ascend_gates cost es q d M)

theorem mapPrice_mono (n m len extra : ℕ) {r L : ℕ} (le : r ≤ L) :
    mapPrice n m r len extra ≤ mapPrice n m L len extra := by
  have h := (resources_mono n m le).2
  unfold mapPrice probePrice
  gcongr

/-- The inverse proof needs only agreement with the solver on all
conditioned inputs. It is independent of how the tape was chosen. -/
theorem tape_inverse {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {td : NiceTD V} {t B n r : ℕ} (h : td.RootValid G t)
    (f : Fin td.introEdges.card ≃ ↥td.introEdges)
    (z : Bus (tapeBits n td.introEdges.card r))
    (ok : ∀ a : Input V, (∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) →
      readCell (evalBits n td.introEdges.card r z (inputBits f a n)).value = packed a t td)
    (a : Input V) (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet)
    (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) :
    let m := td.introEdges.card
    let x := inputBits f a n
    let y := (evalBits n m r z x).value
    y.live = true →
      ∀ (k : Option ℕ) (es : List (Fin m)) (Q D : Finset (Sym2 V)),
      Q ⊆ td.introEdges → D ⊆ Q ∪ (names f es).toFinset →
      let u := indexing n m r z x (sizeBits m k) es (flags f Q) (flags f D)
      let S := bySize (uniqueAt G a (score n y.data.objective)) k
      InverseOn f u (fiber S Q D) := by
  intro m x y live k es Q D sub allEdges u S
  have eq : readCell y = packed a t td := ok a hw
  have hit : packed a t td = some (readValue y.data) := by rw [← eq,readCell,if_pos live]
  have top := ((histogram h req).2 _ hit).2.1
  have same := probe_spec (n := n) (r := r) (B := B) h f z ok a req hw y.data.objective k
  have card (R A) : Radix.count a t td (score n y.data.objective) k R A =
      (fiber S R A).card := by
    rw [count_eq h]
    exact tableCount_card h top k R A
  exact inverse_on same card (evalBits n m r z x).gates es Q D sub allEdges

/-- Choose one tape before the initial masks, weights, size, decision
order and extra masks. A feasible initial result is needed to name the
optimum family. The extra masks may specify an empty subfamily. -/
theorem routed_indices {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {td : NiceTD V} {t : ℕ} (h : td.RootValid G t) (B : ℕ)
    (f : Fin td.introEdges.card ≃ ↥td.introEdges) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let L := td.nodeCount * perNode (t+1) n m
    ∃ r ≤ L, ∃ z : Bus (tapeBits n m r), tapeBits n m r ≤ tapeBits n m L ∧
      ∀ a : Input V, (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet →
        (∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) →
        let x := inputBits f a n
        let y := (evalBits n m r z x).value
        readCell y = packed a t td ∧
        (y.live = true →
          ∀ (k : Option ℕ) (es : List (Fin m)) (Q D : Finset (Sym2 V)),
          Q ⊆ td.introEdges → D ⊆ Q ∪ (names f es).toFinset →
          let u := indexing n m r z x (sizeBits m k) es (flags f Q) (flags f D)
          let S := bySize (uniqueAt G a (score n y.data.objective)) k
          (∀ i, (u.down i).gates ≤ mapPrice n m L es.length 9) ∧
          (∀ M, (u.up M).gates ≤ mapPrice n m L es.length 6) ∧
          InverseOn f u (fiber S Q D)) := by
  intro m n L
  obtain ⟨r,len,z,size,_,ok⟩ := solver h.1 B f
  refine ⟨r,len,z,size,?_⟩
  intro a req hw x y
  have eq : readCell y = packed a t td := ok a hw
  refine ⟨eq,?_⟩
  intro live k es Q D sub allEdges u S
  obtain ⟨down,up⟩ := indexing_gates n m r z x (sizeBits m k) es (flags f Q) (flags f D)
  exact ⟨fun i => (down i).le.trans (mapPrice_mono _ _ _ _ len),
    fun M => (up M).le.trans (mapPrice_mono _ _ _ _ len),
    tape_inverse (n := n) (r := r) (B := B) h f z ok a req hw live k es Q D sub allEdges⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.indexing_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.mapPrice_mono
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.tape_inverse
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.routed_indices
