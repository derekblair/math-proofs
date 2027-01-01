import URMPostorderGraphSimple
import URMSchedule

/-!
Interpret the packet's generated decomposition on the finite type of
vertex words. The support bound justifies conversion from natural names.
Unordered edge keys identify records even when their orientations differ.
-/
set_option autoImplicit false

namespace URMForestLift.Reduction.Summary.Bits.Program.PacketGraph
open URMBitRun.Graph URMSeparator URMTreewidth Finset

variable {p w t : ℕ} {es : List (URMBitRun.Graph.Row p w)} {d : Script.Code p w t}

def td : Script.Code p w t → NiceTD (BitVec p)
  | .leaf => .leaf
  | .add x _ u => .introV (BitVec.ofNat p x) (td u)
  | .drop x _ u => .forgetV (BitVec.ofNat p x) (td u)
  | .edge e _ _ u => .introE e.1.1 e.1.2 (td u)
  | .join l r => .join (td l) (td r)

theorem nodes (d : Script.Code p w t) : (td d).nodeCount = d.nodes := by
  induction d <;> simp only [td,NiceTD.nodeCount,Slots.Tree.nodes, *]

theorem small (es : List (URMBitRun.Graph.Row p w)) :
    ∀ x, Simple.support (tree es) x → x < 2^p := by
  unfold tree
  rw [(Simple.views (Slots.number_ok URMBitRun.Graph.names (Build.group URMBitRun.Graph.names es).2.2)).2.1]
  intro x hx
  obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl
  · exact e.1.1.isLt
  · exact e.1.2.isLt

theorem in_support (d : Script.Code p w t) (x : ℕ) :
    Simple.bag d x → Simple.support d x := by
  induction d with
  | leaf => exact id
  | add _ _ _ ih => exact fun h => Or.imp_right ih h
  | drop _ _ _ ih => exact fun h => ih h.1
  | edge _ _ _ _ ih => exact ih
  | join _ _ il _ => exact fun h => Or.inl (il h)

theorem support_iff (small : ∀ x, Simple.support d x → x < 2^p) (x : BitVec p) :
    x ∈ (td d).allVerts ↔ Simple.support d x.toNat := by
  induction d with
  | leaf => simp [td,NiceTD.allVerts,Simple.support,Slots.mem]
  | add y i u ih =>
    have hy := small y (.inl rfl)
    rw [td,NiceTD.allVerts,mem_insert,Simple.support,← BitVec.toNat_inj,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt hy,ih (fun a ha => small a (.inr ha))]
  | drop _ _ _ ih => exact ih small
  | edge _ _ _ _ ih => exact ih small
  | join l r il ir =>
    rw [td,NiceTD.allVerts,mem_union,Simple.support,
      il (fun a ha => small a (.inl ha)),ir (fun a ha => small a (.inr ha))]

theorem bag_iff (v : Simple.Valid es d) (small : ∀ x, Simple.support d x → x < 2^p)
    (x : BitVec p) : x ∈ (td d).bag ↔ Simple.bag d x.toNat := by
  induction d with
  | leaf => simp [td,NiceTD.bag,Simple.bag,Slots.mem]
  | add y i u ih =>
    have hy := small y (.inl rfl)
    rw [td,NiceTD.bag,mem_insert,Simple.bag,← BitVec.toNat_inj,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt hy,ih v.2.2 (fun a ha => small a (.inr ha))]
  | drop y i u ih =>
    have hy := small y (in_support u y v.1)
    rw [td,NiceTD.bag,mem_erase,Simple.bag,ih v.2 small,and_comm]
    simp only [ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hy]
  | edge _ _ _ _ ih => exact ih v.2.2.2.2.2.2 small
  | join _ _ il _ => exact il v.2.2.2.1 (fun a ha => small a (.inl ha))

private theorem bag_size (v : Simple.Valid es d)
    (small : ∀ x, Simple.support d x → x < 2^p) (h : Simple.Fits t (Simple.bag d)) :
    (td d).bag.card ≤ t+1 := by
  let xs := (td d).bag.toList
  have nd := (nodup_toList (td d).bag).map
    (show Function.Injective (@BitVec.toNat p) from fun _ _ eq => BitVec.toNat_inj.mp eq)
  have size := h (xs.map BitVec.toNat) nd (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact (bag_iff v small x).mp (mem_toList.mp hx))
  simpa only [xs,List.length_map,length_toList] using size

private theorem pair_iff (e : URMBitRun.Graph.Row p w) (x y : BitVec p) :
    s(e.1.1,e.1.2) = s(x,y) ↔ Simple.key e = Simple.canonical x.toNat y.toNat := by
  simp only [Simple.key_iff,URMBitRun.Graph.names,Prod.mk.injEq,BitVec.toNat_inj,Sym2.eq_iff]

theorem edges_iff (d : Script.Code p w t) (x y : BitVec p) :
    s(x,y) ∈ (td d).introEdges ↔
      Simple.canonical x.toNat y.toNat ∈ (Simple.records d).map Simple.key := by
  induction d with
  | leaf => simp [td,NiceTD.introEdges,Simple.records]
  | add _ _ _ ih => exact ih
  | drop _ _ _ ih => exact ih
  | edge e i j u ih =>
    rw [td,NiceTD.introEdges,mem_insert,Simple.records,List.map_append,List.map_singleton,
      List.mem_append,List.mem_singleton,ih,or_comm,eq_comm (a := s(x,y)),pair_iff,
      eq_comm (a := Simple.key e)]
  | join _ _ il ir =>
    rw [td,NiceTD.introEdges,mem_union,Simple.records,List.map_append,List.mem_append,il,ir]

def graph (es : List (URMBitRun.Graph.Row p w)) : SimpleGraph (BitVec p) where
  Adj x y := x ≠ y ∧ Simple.adjacent es x.toNat y.toNat = true
  symm := ⟨fun _ _ h => ⟨h.1.symm,(Simple.symmetric es _ _).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem adj_iff (h : Simple.Promise es) (x y : BitVec p) :
    (graph es).Adj x y ↔ Simple.adjacent es x.toNat y.toNat = true := by
  refine ⟨fun m => m.2,fun m => ⟨?_,m⟩⟩
  rintro rfl
  rw [Simple.irreflexive h] at m
  contradiction

theorem valid (h : Simple.Promise es) (v : Simple.Valid es d)
    (small : ∀ x, Simple.support d x → x < 2^p) :
    (td d).SubtreeValid (graph es) t := by
  induction d with
  | leaf => trivial
  | add y i u ih =>
    have sub : ∀ a, Simple.support u a → a < 2^p := fun a ha => small a (.inr ha)
    refine ⟨?_,bag_size v small v.2.1,ih v.2.2 sub⟩
    rw [support_iff sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (small y (.inl rfl))]
    exact v.1
  | drop y i u ih =>
    refine ⟨?_,ih v.2 small⟩
    rw [bag_iff v.2 small,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (small y (in_support u y v.1))]
    exact v.1
  | edge e i j u ih =>
    have child := v.2.2.2.2.2.2
    exact ⟨(adj_iff h _ _).mpr v.1,(bag_iff child small _).mpr v.2.1,
      (bag_iff child small _).mpr v.2.2.1,fun m => v.2.2.2.2.1 ((edges_iff u _ _).mp m),
      ih child small⟩
  | join l r il ir =>
    have sl : ∀ a, Simple.support l a → a < 2^p := fun a ha => small a (.inl ha)
    have sr : ∀ a, Simple.support r a → a < 2^p := fun a ha => small a (.inr ha)
    obtain ⟨same,cross,disj,vl,vr⟩ := v
    refine ⟨?_,?_,?_,il vl sl,ir vr sr⟩
    · ext x
      rw [bag_iff vl sl,bag_iff vr sr,same]
    · intro x hx
      obtain ⟨a,b⟩ := mem_inter.mp hx
      exact (bag_iff vl sl _).mpr ((cross _).mpr
        ⟨(support_iff sl _).mp a,(support_iff sr _).mp b⟩)
    · apply Finset.disjoint_left.mpr
      intro e
      induction e using Sym2.ind with
      | _ x y => exact fun a b => disj _ ((edges_iff l _ _).mp a) ((edges_iff r _ _).mp b)

theorem root (h : Simple.Promise es) :
    (td (tree es)).RootValid (graph es) (width es) := by
  obtain ⟨v,empty,_,_,all⟩ := Simple.root h
  refine ⟨valid h v (small es),?_,?_⟩
  · ext x
    rw [bag_iff v (small es),empty]
    simp [Slots.mem]
  · ext e
    induction e using Sym2.ind with
    | _ x y => exact (edges_iff _ x y).trans ((all _ _).symm.trans (adj_iff h x y).symm)

def mask (es : List (URMBitRun.Graph.Row p w)) (f : URMBitRun.Graph.Row p w → Bool) :=
  ((es.filter f).map fun e => s(e.1.1,e.1.2)).toFinset

def input (es : List (URMBitRun.Graph.Row p w)) : Input (BitVec p) where
  required := mask es (fun e => e.2.1)
  allowed := mask es (fun e => e.2.2.1)
  weight := Sym2.lift ⟨fun x y =>
    ((Simple.lookup es x.toNat y.toNat).map fun e => e.2.2.2.toInt).getD 0,by
      intro x y
      have eq := (Simple.canonical_eq x.toNat y.toNat y.toNat x.toNat).mpr (.inr rfl)
      simp only [Simple.lookup,eq]⟩

private theorem mask_eq (h : Simple.Promise es) {e : URMBitRun.Graph.Row p w} (m : e ∈ es)
    (f : URMBitRun.Graph.Row p w → Bool) :
    decide (s(e.1.1,e.1.2) ∈ mask es f) = f e := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,mask,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨a,ha,eq⟩
    obtain ⟨mem,flag⟩ := List.mem_filter.mp ha
    have found := (Simple.lookup_iff h (URMBitRun.Graph.names e).1 (URMBitRun.Graph.names e).2 a).mpr
      ⟨mem,(Simple.key_iff ..).mp ((pair_iff a _ _).mp eq)⟩
    have same := Option.some.inj (found.symm.trans (Simple.lookup_both h m).1)
    exact same ▸ flag
  · intro flag
    exact ⟨e,List.mem_filter.mpr ⟨m,flag⟩,rfl⟩

theorem fields (h : Simple.Promise es) {e : URMBitRun.Graph.Row p w} (m : e ∈ es) :
    decide (s(e.1.1,e.1.2) ∈ (input es).required) = e.2.1 ∧
    decide (s(e.1.1,e.1.2) ∈ (input es).allowed) = e.2.2.1 ∧
    (input es).weight s(e.1.1,e.1.2) = e.2.2.2.toInt := by
  refine ⟨mask_eq h m _,mask_eq h m _,?_⟩
  change ((Simple.lookup es (URMBitRun.Graph.names e).1 (URMBitRun.Graph.names e).2).map fun a => a.2.2.2.toInt).getD 0 = _
  rw [(Simple.lookup_both h m).1]
  rfl

theorem required (h : Simple.Promise es) : (input es).required ⊆ (td (tree es)).introEdges := by
  intro z hz
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  apply (edges_iff _ _ _).mpr
  exact List.mem_map.mpr ⟨e,(Simple.root h).2.2.1.mem_iff.mpr (List.mem_filter.mp mem).1,rfl⟩

end URMForestLift.Reduction.Summary.Bits.Program.PacketGraph

#print axioms URMForestLift.Reduction.Summary.Bits.Program.PacketGraph.nodes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.PacketGraph.small
#print axioms URMForestLift.Reduction.Summary.Bits.Program.PacketGraph.in_support
#print axioms URMForestLift.Reduction.Summary.Bits.Program.PacketGraph.support_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.PacketGraph.bag_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.PacketGraph.edges_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.PacketGraph.adj_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.PacketGraph.valid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.PacketGraph.root
#print axioms URMForestLift.Reduction.Summary.Bits.Program.PacketGraph.fields
#print axioms URMForestLift.Reduction.Summary.Bits.Program.PacketGraph.required
