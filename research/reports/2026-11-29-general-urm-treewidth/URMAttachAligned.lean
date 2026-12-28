import URMAttachFull

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
open Returns Linker Linker.Producer KeyBits KeyBits.Canon
variable {b w h k n m : ℕ}

theorem two_aligned (buf : Buffer w h n m) (l r : Script b w n m) (u v : Tree b)
    (left : AlignedAt l buf u) (right : AlignedAt r (assemble l buf).value.buf v) :
    let gs := (keys m u).map fun x =>
      (keys m v).map fun y => fixedSeeds w n (m := m) (Program.join x y)
    AlignedAt (.two l r (rawInput m (.join u v)) gs) buf (.join u v) := by
  intro gs
  let a := (assemble l buf).value
  let z := (assemble r a.buf).value
  have groups : a.rows.length = gs.length := by
    simp only [gs,List.length_map]
    exact row_length left
  have inner : ∀ g ∈ gs, z.rows.length = g.length := by
    intro g hg
    unfold gs at hg
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hg
    rw [List.length_map]
    exact row_length right
  have len := binary_length a.rows z.rows (keys m u) (keys m v)
    (row_length left) (row_length right)
  simp only [join_layer,layer] at len
  have count : (binary a.rows z.rows gs).length = (rawInput m (.join u v)).length := by
    rw [← raw_payloads,List.length_map]
    exact len
  refine ⟨⟨left.1,right.1,groups,inner,count,?_⟩,raw_keys z.buf (.join u v) _ count⟩
  simp only [paired_eq,binary_unpack,start]
  exact pump_empty _ _ _ count

/-- For every generated description, neither a child-group zip
nor a job-payload zip truncates. This does not require a graph
validity hypothesis or a bound on the initial register clock. -/
theorem generated (n m : ℕ) (o : Outline b k) (buf : Buffer ((k+1)+(k+1)) h n m) :
    AlignedAt (description n m o) buf (openTree o) := by
  let w := (k+1)+(k+1)
  induction o generalizing buf with
  | leaf =>
    simp only [description,openTree,assemble,AlignedAt]
    constructor
    · apply leaf_full
      rfl
    · apply raw_keys
      rfl
  | add x c ih =>
    exact one_aligned buf _ (openTree c) (.add x (openTree c)) (addGroup w n m x) _
      (ih buf) (fun u => fixed_parallel w n (introVisits u.2.2) (rawIntro (R := Word m) x u))
      (add_layer w n m x (openTree c))
  | drop x c ih =>
    exact one_aligned buf _ (openTree c) (.drop x (openTree c)) (dropGroup w n m x) _
      (ih buf) (fun u => fixed_parallel w n 1 (rawForget (R := Word m) x u))
      (drop_layer w n m x (openTree c))
  | edge x y p c ih =>
    let e := (Dense.orient k p.1 p.2).value
    exact one_aligned buf _ (openTree c) (.edge x y false true 0 (openTree c))
      (edgeGroup n m e x y) _ (ih buf) (edge_parallel n m e x y)
      (edge_layer n m e x y (openTree c))
  | join l r il ir =>
    exact two_aligned buf _ _ (openTree l) (openTree r) (il buf) (ir _)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.two_aligned
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.generated
