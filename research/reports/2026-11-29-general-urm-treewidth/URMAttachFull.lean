import URMAttachGroups

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
open Returns Linker Linker.Producer KeyBits KeyBits.Canon
variable {b w h n m : ℕ}

/-- Both zip lengths agree, and the actual cursor has no residual
payload. At joins the inner equality includes every empty group. -/
def Full : Script b w n m → Buffer w h n m → Prop
  | .leaf us xs, _ =>
    xs.length = us.length ∧ (seeds (h := h) id xs (start us)).1.pending = []
  | .one c us gs, buf =>
    let xs := (assemble c buf).value.rows
    Full c buf ∧ xs.length = gs.length ∧ (unary xs gs).length = us.length ∧
      (single xs gs (start us)).1.pending = []
  | .two l r us gs, buf =>
    let a := (assemble l buf).value
    let ys := (assemble r a.buf).value.rows
    Full l buf ∧ Full r a.buf ∧ a.rows.length = gs.length ∧
      (∀ g ∈ gs, ys.length = g.length) ∧ (binary a.rows ys gs).length = us.length ∧
      (paired (a.rows.map Prod.snd) ys gs (start us)).1.pending = []

def AlignedAt (data : Script b w n m) (buf : Buffer w h n m) (t : Tree b) :=
  Full data buf ∧
    (assemble data buf).value.rows.map Prod.fst = (keys m t).map encodeKey

theorem row_length {data : Script b w n m} {buf : Buffer w h n m} {t : Tree b}
    (ok : AlignedAt data buf t) :
    (assemble data buf).value.rows.length = (keys m t).length := by
  simpa only [List.length_map] using congrArg List.length ok.2

theorem leaf_full (buf : Buffer w h n m) (us : List (Payload b)) (xs : List (Seed w n m))
    (len : xs.length = us.length) : Full (.leaf us xs) buf := by
  refine ⟨len,?_⟩
  simp only [seeds_eq,List.map_id,start]
  apply pump_empty
  rw [List.length_map,len]

theorem one_aligned (buf : Buffer w h n m) (c : Script b w n m) (t d : Tree b)
    (step : State b → BranchGroup b (Actions w n m)) (gs : List (Actions w n m))
    (child : AlignedAt c buf t) (ok : ∀ u, Parallel (step u))
    (eq : across (keys m t) step = layer m d gs) :
    AlignedAt (.one c (rawInput m d) gs) buf d := by
  let a := (assemble c buf).value
  have groups : a.rows.length = gs.length := by
    have size := congrArg (fun g : BranchGroup b (List (Actions w n m)) => g.actions.length) eq
    simp only [across,layer,List.length_map] at size
    exact (row_length child).trans size
  have len := unary_length a.rows (keys m t) step (row_length child) ok
  rw [eq] at len
  have count : (unary a.rows gs).length = (rawInput m d).length := by
    rw [← raw_payloads,List.length_map]
    exact len
  refine ⟨⟨child.1,groups,count,?_⟩,raw_keys a.buf d _ count⟩
  simp only [single_eq,start]
  exact pump_empty _ _ _ count

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.row_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.leaf_full
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.one_aligned
