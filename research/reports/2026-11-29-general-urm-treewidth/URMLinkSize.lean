import URMLinkGroups

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template
open KeyBits URMChoice URMTreewidth

variable {V : Type} [LinearOrder V] [Fintype V] {b t w : ℕ}

theorem fields_bound (m : ℕ) (tree : Tree b) (d : ℕ) (xs : List Bool)
    (le : xs.length ≤ rowLimit b (rowLimit b (groupLimit b d))) :
    ((series (payloadField b)).write (rawInput m tree)).length + xs.length + 2 ≤
      nodeLimit b d := by
  have raw := raw_bound m tree
  have cost := framed_bound b d
  omega

/-- The actual serialized template, including all group terminators,
requires only one factor of the attempt bound. -/
theorem tape_bound (p : BitField (Sym2 V) w) (n m : ℕ) (td : NiceTD V)
    (f : V → Fin (t+1)) :
    (tape (script p n m td f)).length ≤ td.nodeCount * nodeLimit (t+1) (seedWidth w n m) := by
  let d := seedWidth w n m
  let b := t+1
  let c := series (seedField w n m)
  have grow := grow_row b (groupLimit b d)
  have more := grow_row b (rowLimit b (groupLimit b d))
  induction td generalizing f with
  | leaf =>
    have xs := fixed_bound w n (m := m) [(key (initial b),0,1)]
      ((by decide : 1 ≤ 2).trans (two_branches b))
    have price := fields_bound m (schedule (unrestricted V) .leaf f) d _
      ((xs.trans grow).trans more)
    simp only [script,tape,List.length_cons,List.length_append,NiceTD.nodeCount,one_mul]
    exact price
  | introV v child ih =>
    have xs := row_bound c m child f (fun u => fixedSeeds w n (introduce (f v) u))
      (groupLimit b d) (fun u hu => fixed_bound w n (m := m) _ (intro_length (f v) u hu))
    have price := fields_bound m (schedule (unrestricted V) (.introV v child) f) d _
      (xs.trans more)
    have sub := ih f
    simp only [script,tape,List.length_cons,List.length_append,NiceTD.nodeCount,add_mul,one_mul]
    dsimp only [b,d,c] at price
    omega
  | forgetV v child ih =>
    let g := Program.restore (child.bag.erase v) f v
    have xs := row_bound c m child g (fun u => fixedSeeds w n (forget (g v) u))
      (groupLimit b d) (fun u _ => fixed_bound w n (m := m) _ (drop_length (g v) u))
    have price := fields_bound m (schedule (unrestricted V) (.forgetV v child) f) d _
      (xs.trans more)
    have sub := ih g
    simp only [script,tape,List.length_cons,List.length_append,NiceTD.nodeCount,add_mul,one_mul]
    dsimp only [b,d,c,g] at price sub
    omega
  | introE u v child ih =>
    have xs := row_bound c m child f (edgeSeeds n m (p.bits s(u,v)) (f u) (f v))
      (groupLimit b d) (fun x _ => edge_bound n m (p.bits s(u,v)) (f u) (f v) x)
    have price := fields_bound m (schedule (unrestricted V) (.introE u v child) f) d _
      (xs.trans more)
    have sub := ih f
    simp only [script,tape,List.length_cons,List.length_append,NiceTD.nodeCount,add_mul,one_mul]
    dsimp only [b,d,c] at price
    omega
  | join l r il ir =>
    have xs := row_bound (series c) m l f (fun u =>
      (labels m r f).map fun v => fixedSeeds w n (m := m) (Program.join u v))
      (rowLimit b (groupLimit b d)) (fun u hu =>
        row_bound c m r f (fun v => fixedSeeds w n (Program.join u v)) (groupLimit b d)
          (fun v hv => fixed_bound w n (m := m) _ (join_length u v hu hv)))
    have price := fields_bound m (schedule (unrestricted V) (.join l r) f) d _ xs
    have left := il f
    have right := ir f
    simp only [script,tape,List.length_cons,List.length_append,NiceTD.nodeCount,add_mul,one_mul]
    dsimp only [b,d,c] at price
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template.fields_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template.tape_bound
