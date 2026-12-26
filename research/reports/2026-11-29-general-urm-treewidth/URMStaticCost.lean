import URMStaticShape

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static
open URMChoice URMTreewidth
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ}

/-- The same straight-line budget applies to every setting of the
input ports. The key lists are resolved while making the circuit. -/
theorem build_network (n m : ℕ) (td : NiceTD V) (f : V → Fin (t+1)) :
    Make n ∅ (td.nodeCount * perNode (t+1) n m) (targets (network m td f)) := by
  induction td generalizing f with
  | leaf =>
    rw [network,NiceTD.nodeCount,one_mul]
    refine make_node (each_literals n ∅ _) ?_ (by omega)
    exact incoming_length (base m : Word m) (Tree.empty (b := t+1))
  | introV v c ih =>
    rw [network,NiceTD.nodeCount,add_mul,one_mul]
    refine (ih f).thenDo ?_
    refine make_node ?_ (raw_length (align_intro m v c f (network_aligned m c f)))
      (Nat.le_add_right (1 + priceP n m) (priceP n m))
    exact each_expand Set.subset_union_right (fun _ => each_literals n _ _)
  | forgetV v c ih =>
    rw [network,NiceTD.nodeCount,add_mul,one_mul]
    let g := restore (c.bag.erase v) f v
    refine (ih g).thenDo ?_
    have h := align_forget m v c f (network_aligned m c)
    refine make_node ?_ (raw_length h) (Nat.le_add_right (1 + priceP n m) (priceP n m))
    exact each_expand Set.subset_union_right (fun _ => each_literals n _ _)
  | introE u v c ih =>
    rw [network,NiceTD.nodeCount,add_mul,one_mul]
    refine (ih f).thenDo ?_
    refine make_node ?_ (raw_length (align_insert m u v c f (network_aligned m c f)))
      (Nat.le_add_right (1 + priceP n m) (priceP n m))
    exact each_expand Set.subset_union_right (each_edge n _ s(u,v) (f u) (f v))
  | join l r il ir =>
    rw [network,NiceTD.nodeCount,add_mul,one_mul,add_mul]
    refine ((il f).both (ir f)).thenDo ?_
    have h := align_join m l r f (network_aligned m l f) (network_aligned m r f)
    refine make_node (c := 1 + priceP n m + priceP n m) ?_ (raw_length h) le_rfl
    refine each_expand (fun _ hz => Or.inr (Or.inl hz)) ?_
    intro j
    exact each_expand (fun _ hz => Or.inr (Or.inr hz)) (fun _ => each_literals n _ _)

/-- The root key is known to the compiler. Fetch is wiring to the
unique stored expression, or a permanently absent constant. -/
theorem build_output (n t : ℕ) (td : NiceTD V) :
    ∃ j S, Built n j S ∧ j ≤ td.nodeCount * perNode (t+1) n td.introEdges.card ∧
      output t td ∈ S := by
  let f := fun _ : V => (0 : Fin (t+1))
  have net := build_network n td.introEdges.card td f
  have root := net.thenDo (make_fetch n (key (initial (t+1)))
    (xs := network td.introEdges.card td f) Set.subset_union_right)
  obtain ⟨j,S,hj,le,_,has⟩ := root 0 ∅ .start Set.Subset.rfl
  exact ⟨j,S,hj,by simpa using le,has rfl⟩

theorem cost_formula (b n m : ℕ) :
    let s := n+1
    let k := width m
    perNode b n m = 2^attemptBits b * (22*k*k + 13*k + 41*s + 4) := by
  intro s k
  unfold perNode priceP priceA
  dsimp only [k,s]
  ring

/-- One circuit, then universal quantification over requirements,
allowances and signed weights. The live flag gives feasibility. -/
theorem fixed_histogram {G : SimpleGraph V} {td : NiceTD V} (h : td.RootValid G t) (B : ℕ) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    ∃ j S, Built n j S ∧ j ≤ td.nodeCount * perNode (t+1) n m ∧
      output t td ∈ S ∧
      ∀ a : Input V, (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet →
        (∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) →
        let z := run (ports a n) (output t td)
        (z.live = false ↔ ∀ w, ¬ (uniqueAt G a w).Nonempty) ∧
        (z.live = true →
          let w := score n z.data.objective
          (uniqueAt G a w).Nonempty ∧ (∀ u, (uniqueAt G a u).Nonempty → u ≤ w) ∧
          ∀ i : Fin (m+1), number (m+1) (fieldBits m z.data.residue i) =
            ((uniqueAt G a w).filter (fun M => M.card = i.val)).card) := by
  intro m n
  obtain ⟨j,S,hj,le,has⟩ := build_output n t td
  refine ⟨j,S,hj,le,has,?_⟩
  intro a req hw z
  have eq : readCell z = packed a t td := network_result a h.1 B hw
  obtain ⟨absent,found⟩ := histogram h req
  constructor
  · rw [← absent,← eq,readCell]
    cases z.live <;> simp
  intro live
  have hit : packed a t td = some (readValue z.data) := by rw [← eq,readCell,if_pos live]
  obtain ⟨feasible,best,fields⟩ := found _ hit
  exact ⟨feasible,best,fun i => (fieldBits_spec m z.data.residue i).trans (fields i.val)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.build_network
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.build_output
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.cost_formula
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.fixed_histogram
