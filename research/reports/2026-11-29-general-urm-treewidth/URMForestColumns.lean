import URMForestPorts

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset
variable {v m d : ℕ}

/-- The array extents depend only on the input dimensions. The three
size words determine which prefixes have a meaning as row fields. -/
structure Columns (v m d : ℕ) where
  bagSize : Bus (d+1)
  privateSize : Bus (d+1)
  edgeSize : Bus (d+1)
  labels : Fin v → Bus (d+3)
  scores : Fin m → Bus (d+2)
  ports : Bool → Fin m → Bus (d+2)

def labelWord (a c : Bool) (r : Bus (d+1)) : Bus (d+3) :=
  Fin.cases a (Fin.cases c r)

def scoreWord (low : Bool) (r : Bus (d+1)) : Bus (d+2) :=
  Fin.cases (Bool.xor low true) r

/-- Share each address table between all columns of the same block.
The two endpoint buses use the same surviving occurrence mask as the
selection bit and rank. No input to this circuit needs sorted names. -/
def routeColumns (a keep : Fin v → Bool) (h : Fin m → Bool)
    (live cover : Fin v → Bool) (low : Fin m → Bool) (ends : Port m → Bus d)
    (r : Token v m → Bus (d+1)) : Output (Columns v m d) :=
  let p := privateBits a keep
  let bags := addresses d a
  let edges := addresses d h
  let count := belowWord p.value (digits d v)
  let names := fun x => renamePort a p.value (ends x)
  let labels := gatherColumn a bags.value.1
    (fun i => labelWord (live i) (cover i) (r (.inl i)))
  let scores := gatherColumn h edges.value.1 (fun i => scoreWord (low i) (r (.inr i)))
  let ports := fun b : Bool => gatherColumn h edges.value.1 (fun i => (names (i,b)).value)
  ⟨⟨bags.value.2,count.value,edges.value.2,labels.value,scores.value,fun b => (ports b).value⟩,
    p.gates+m + (bags.gates+edges.gates+count.gates) + (∑ x, (names x).gates) +
      labels.gates + (scores.gates+(ports false).gates+(ports true).gates)⟩

def columnPrice (v m d : ℕ) :=
  2*v+m + (addressPrice v d + addressPrice m d + belowPrice v d) +
    (m*2)*portPrice v d + gatherPrice v d (d+3) + 3*gatherPrice m d (d+2)

theorem routeColumns_gates (a keep : Fin v → Bool) (h : Fin m → Bool)
    (live cover : Fin v → Bool) (low : Fin m → Bool) (ends : Port m → Bus d)
    (r : Token v m → Bus (d+1)) :
    (routeColumns a keep h live cover low ends r).gates = columnPrice v m d := by
  have three (k : ℕ) : k+k+k = 3*k := by omega
  simp only [routeColumns,gatherColumn_gates,renamePort_gates,addresses_gates,belowWord_gates,
    privateBits,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,Port,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,three,columnPrice]

variable (B T : Finset (Fin v)) (t : URMForestLift.Reduction.Tree (Fin m) (Fin v))
    (cover : Fin v → Bool) (w : Fin m → Weight) (r : Token v m → Bus (d+1))

def treeColumns :=
  routeColumns (maskBits B) (maskBits t.vertices) (maskBits t.edges) (maskBits T) cover
    (fun i => (ofLex (w i)).2) (fun x => digits d (endpoint t.ends x).val) r

theorem treeColumns_gates : (treeColumns B T t cover w r).gates = columnPrice v m d :=
  by simp only [treeColumns,routeColumns_gates]

theorem treeColumns_lengths (hv : v < 2^d) (hm : m < 2^d) :
    let z := (treeColumns B T t cover w r).value
    number (d+1) z.bagSize = B.card ∧
    number (d+1) z.privateSize = (t.vertices \ B).card ∧
    number (d+1) z.edgeSize = t.edges.card := by
  simp only [treeColumns,routeColumns,addresses,privateBits_spec,belowWord_size B hv,
    belowWord_size (t.vertices \ B) hv,belowWord_size t.edges hm,
    number_digits _ _ ((mask_size B).trans_lt (wider_fit hv)),
    number_digits _ _ ((mask_size (t.vertices \ B)).trans_lt (wider_fit hv)),
    number_digits _ _ ((mask_size t.edges).trans_lt (wider_fit hm))] <;> exact ⟨rfl,rfl,rfl⟩

theorem treeColumns_label (hv : v < 2^d) (j : Fin B.card) :
    (treeColumns B T t cover w r).value.labels (padIndex B j) =
      let i := B.orderEmbOfFin rfl j
      labelWord (maskBits T i) (cover i) (r (.inl i)) :=
  gatherColumn_at B hv (fun i => labelWord (maskBits T i) (cover i) (r (.inl i))) j

theorem treeColumns_score (hm : m < 2^d) (j : Fin t.edges.card) :
    (treeColumns B T t cover w r).value.scores (padIndex t.edges j) =
      let i := t.edges.orderEmbOfFin rfl j
      scoreWord (ofLex (w i)).2 (r (.inr i)) :=
  gatherColumn_at t.edges hm (fun i => scoreWord (ofLex (w i)).2 (r (.inr i))) j

theorem treeColumns_port (hm : m < 2^d) (b : Bool) (j : Fin t.edges.card) :
    (treeColumns B T t cover w r).value.ports b (padIndex t.edges j) =
      (renamePort (maskBits B) (maskBits (t.vertices \ B))
        (digits d (endpoint t.ends (t.edges.orderEmbOfFin rfl j,b)).val)).value := by
  simp only [treeColumns,routeColumns,privateBits_spec,gatherColumn_at t.edges hm]

theorem treeColumns_ends (hv : v < 2^d) (hm : m < 2^d) (j : Fin t.edges.card) :
    let u := fun b => readPort B.card (t.vertices \ B).card
      ((treeColumns B T t cover w r).value.ports b (padIndex t.edges j))
    let p := URMForestLift.Reduction.Output.endpoints B t j
    u false = some p.1 ∧ u true = some p.2 := by
  let e := t.edges.orderIsoOfFin rfl j
  have inside := t.inside e.val e.property
  simp only [treeColumns_port B T t cover w r hm]
  exact ⟨renamePort_spec B t hv ⟨(t.ends e.val).1,inside.1⟩,
    renamePort_spec B t hv ⟨(t.ends e.val).2,inside.2⟩⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.routeColumns_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.treeColumns_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.treeColumns_lengths
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.treeColumns_label
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.treeColumns_score
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.treeColumns_port
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.treeColumns_ends
