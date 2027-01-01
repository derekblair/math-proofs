import URMCells
import URMPostorderGraphForestPins

/-!
Relate the numbered Mathlib rows to the direct packet fields. Use
the radix enumeration for the two simultaneous comparison constraints
of URMCells. These are representations before forest canonicalization.
-/
set_option autoImplicit false
namespace URMForestLift.Reduction.Summary.Bits.Packet
open URMBitRun.Graph.ForestKey (Bound Key)
open URMBitRun.Graph hiding Row
variable {b n m R : ℕ}

abbrev NumberedRow (b : ℕ) := Σ n : Bound b, Σ m : Bound b, Row b n.val m.val

def layer (b n m : ℕ) : Row b n m ≃ ForestKey.Shape b n m :=
  Equiv.cast (by
    simp [Row,Token,Vertex,ForestKey.Shape,ForestKey.Token,ForestKey.Vertex])

def layout (b : ℕ) : NumberedRow b ≃ Key b :=
  Equiv.sigmaCongrRight fun n => Equiv.sigmaCongrRight fun m => layer b n.val m.val

def write (x : NumberedRow b) := ForestKey.put (layout b x)

def read (b : ℕ) (k : BitVec (Width.key b)) : Option (NumberedRow b) :=
  (ForestKey.get b k).map (layout b).symm

theorem recover (x : NumberedRow b) : read b (write x) = some x := by
  simp [read,write,ForestKey.read]

theorem represents (hn : n ≤ 3*b) (hm : m ≤ 3*b)
    (a d : Fin b → Bool) (p : Fin m → Vertex b n × Vertex b n)
    (s : Fin m → Bool) (r : Token b m → ℚ) :
    ∃ (x : Row b n m) (k : BitVec (Width.key b)),
      read b k = some ⟨⟨n,by omega⟩,⟨m,by omega⟩,x⟩ ∧
      (decode x).read = pack (fun i => a i) (fun i => d i) p (fun i => s i) r := by
  obtain ⟨x,_,h⟩ := rows_complete a d p s r
  exact ⟨x,write (b := b) ⟨⟨n,by omega⟩,⟨m,by omega⟩,x⟩,recover _,h⟩

variable {T : Type} [Fintype T]

def name (e : T ≃ Fin (Fintype.card T)) (f : ForestPins.Pins (Fintype.card T)) :
    Code T := fun t => f (e t)

def codes (e : T ≃ Fin (Fintype.card T)) :=
  (ForestPins.orders (Fintype.card T)).map (name e)

theorem allCodes (e : T ≃ Fin (Fintype.card T)) :
    (codes e).Nodup ∧ ∀ c : Code T, c ∈ codes e := by
  obtain ⟨_,nd,mem⟩ := ForestPins.exhaustive (Fintype.card T)
  have inv (f : ForestPins.Pins (Fintype.card T)) : name e f ∘ e.symm = f := by
    funext i
    simp [name]
  constructor
  · exact nd.map (Function.LeftInverse.injective (g := fun x : Code T => x ∘ e.symm) inv)
  · intro c
    exact List.mem_map.mpr ⟨c ∘ e.symm,mem _,by funext i; simp [name]⟩

variable [DecidableEq T]

def keep (a d : T → Bool) (p q : T → T → Bool) (c : Code T) :=
  decide (indexRank c = c ∧ Fits a p c ∧ Fits d q c)

theorem keep_iff (a d : T → Bool) (p q : T → T → Bool) (c : Code T) :
    keep a d p q c = true ↔ c ∈ refinements a d p q := by
  simp [keep,refinements]

def cells (e : T ≃ Fin (Fintype.card T)) (a d : T → Bool) (p q : T → T → Bool) :=
  (codes e).filter (keep a d p q)

theorem selected (e : T ≃ Fin (Fintype.card T)) (a d : T → Bool) (p q : T → T → Bool) :
    (cells e a d p q).Nodup ∧ (cells e a d p q).toFinset = refinements a d p q := by
  refine ⟨List.filter_sublist.nodup (allCodes e).1,?_⟩
  ext c
  simp [cells,(allCodes e).2,keep_iff]

def offers (e : T ≃ Fin (Fintype.card T)) (le : Fintype.card T ≤ 7*b+1)
    (a d : T → Bool) (p q : T → T → Bool)
    (emit : Code T → Option (ForestPins.Entry b R)) : ForestTrial.Offers b R :=
  ForestPins.proposals le none fun f =>
    let c := name e f
    if keep a d p q c then emit c else none

omit [DecidableEq T] in
theorem ordered (e : T ≃ Fin (Fintype.card T)) (le : Fintype.card T ≤ 7*b+1)
    (a d : T → Bool) (p q : T → T → Bool)
    (emit : Code T → Option (ForestPins.Entry b R)) :
    (offers e le a d p q emit).val = (cells e a d p q).filterMap emit := by
  simp [offers,ForestPins.proposals,cells,codes,List.filterMap_filter,List.filterMap_map]

theorem emitted (e : T ≃ Fin (Fintype.card T)) (le : Fintype.card T ≤ 7*b+1)
    (a d : T → Bool) (p q : T → T → Bool)
    (emit : Code T → Option (ForestPins.Entry b R)) (x : ForestPins.Entry b R) :
    x ∈ (offers e le a d p q emit).val ↔
      ∃ r : T → ℚ, Fits a p r ∧ Fits d q r ∧ emit (indexRank r) = some x := by
  rw [ordered,List.mem_filterMap]
  constructor
  · rintro ⟨c,hc,h⟩
    rw [← List.mem_toFinset,(selected e a d p q).2] at hc
    obtain ⟨r,l,v,eq⟩ := realize a d p q hc
    exact ⟨r,l,v,by rw [eq,h]⟩
  · rintro ⟨r,l,v,h⟩
    refine ⟨indexRank r,?_,h⟩
    rw [← List.mem_toFinset,(selected e a d p q).2]
    exact (complete a d p q r).mpr ⟨l,v⟩

end URMForestLift.Reduction.Summary.Bits.Packet

#print axioms URMForestLift.Reduction.Summary.Bits.Packet.layout
#print axioms URMForestLift.Reduction.Summary.Bits.Packet.recover
#print axioms URMForestLift.Reduction.Summary.Bits.Packet.represents
#print axioms URMForestLift.Reduction.Summary.Bits.Packet.allCodes
#print axioms URMForestLift.Reduction.Summary.Bits.Packet.selected
#print axioms URMForestLift.Reduction.Summary.Bits.Packet.ordered
#print axioms URMForestLift.Reduction.Summary.Bits.Packet.emitted
