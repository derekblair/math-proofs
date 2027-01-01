import URMForestGraph
import URMPostorderGraphReslot

/-!
The slot script of the separator tree is the actual numbered program
on its finite nice decomposition. At a forget, compare the minimum
over a list of used slots with the minimum of a finset complement.
-/
set_option autoImplicit false
namespace URMForestLift.Reduction.Summary.Bits.Program.PacketGraph
open URMBitRun.Graph URMSeparator URMTreewidth Finset
variable {p w t : ℕ} {es : List (URMBitRun.Graph.Row p w)} {d : Script.Code p w t}

def program : Script.Code p w t → Tree (t+1)
  | .leaf => .empty
  | .add _ i u => .add i (program u)
  | .drop _ i u => .drop i (program u)
  | .edge e i j u => .edge i j e.2.1 e.2.2.1 e.2.2.2.toInt (program u)
  | .join l r => .join (program l) (program r)

def slots (p : ℕ) (r : Slots.Map t) (x : BitVec p) := r x.toNat

theorem firstFree {r : Slots.Map t} {i : Fin (t+1)} (v : Simple.Valid es d)
    (small : ∀ x, Simple.support d x → x < 2^p) (m : Slots.Minimum (Simple.bag d) r i) :
    vacant (td d).bag (slots p r) = i := by
  let free := univ \ (td d).bag.image (slots p r)
  have hi : i ∈ free := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hit
    obtain ⟨x,hx,eq⟩ := mem_image.mp hit
    exact m.1 _ ((bag_iff v small x).mp hx) eq
  have ne : free.Nonempty := ⟨i,hi⟩
  rw [vacant,dite_eq_left ne]
  refine le_antisymm (min'_le _ _ hi) (le_of_not_gt ?_)
  intro lt
  obtain ⟨x,hx,eq⟩ := m.2 (free.min' ne) lt
  have fit := small x (in_support d x hx)
  apply (mem_sdiff.mp (min'_mem free ne)).2
  refine mem_image.mpr ⟨BitVec.ofNat p x,?_,?_⟩
  · rw [bag_iff v small,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
    exact hx
  · rw [slots,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
    exact eq

theorem sameSchedule (h : Simple.Promise es) (v : Simple.Valid es d)
    (small : ∀ x, Simple.support d x → x < 2^p) (r : Slots.Map t)
    (wire : Slots.Wired URMBitRun.Graph.names d (Simple.bag d) r) :
    schedule (input es) (td d) (slots p r) = program d := by
  induction d generalizing r with
  | leaf => rfl
  | add x i u ih =>
    rw [Slots.Wired] at wire
    have hx := small x (.inl rfl)
    have bag : (fun y => Simple.bag (.add x i u) y ∧ y ≠ x) = Simple.bag u := by
      funext y
      have miss : ¬Simple.bag u x := fun m => v.1 (in_support u x m)
      simp only [Simple.bag]
      grind
    rw [bag] at wire
    rw [td,schedule,program,ih v.2.2 (fun a ha => small a (.inr ha)) r wire.2,
      wire.1,slots,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx]
  | drop x i u ih =>
    rw [Slots.Wired] at wire
    have hx := small x (in_support u x v.1)
    have bag : (fun y => y = x ∨ Simple.bag (.drop x i u) y) = Simple.bag u := by
      funext y
      have hit := v.1
      simp only [Simple.bag]
      grind
    have next := wire.2
    rw [bag] at next
    have eq : restore ((td u).bag.erase (BitVec.ofNat p x)) (slots p r) (BitVec.ofNat p x) =
        slots p (Slots.restore r x i) := by
      have free := firstFree v small wire.1
      rw [td,NiceTD.bag] at free
      funext y
      simp only [restore,free,slots,Slots.restore,← BitVec.toNat_inj,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hx]
    rw [td,schedule,program]
    rw [eq,ih v.2 small _ next,slots,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx]
    simp [Slots.restore]
  | edge e i j u ih =>
    rw [Slots.Wired] at wire
    have mem := ((Simple.lookup_iff h _ _ e).mp v.2.2.2.2.2.1).1
    obtain ⟨req,allow,weight⟩ := fields h mem
    rw [td,schedule,program,req,allow,weight,wire.1,wire.2.1,
      ih v.2.2.2.2.2.2 small r wire.2.2]
    rfl
  | join l q il iq =>
    rw [Slots.Wired,Simple.bag] at wire
    have right := wire.2
    rw [v.1] at right
    rw [td,schedule,program,il v.2.2.2.1 (fun a ha => small a (.inl ha)) r wire.1,
      iq v.2.2.2.2 (fun a ha => small a (.inr ha)) r right]

theorem numbered (h : Simple.Promise es) :
    instructions (input es) (width es) (td (tree es)) = program (tree es) := by
  obtain ⟨v,empty,_⟩ := Simple.root h
  apply sameSchedule h v (small es) (fun _ => 0)
  rw [empty]
  exact Slots.number_wired URMBitRun.Graph.names _

end URMForestLift.Reduction.Summary.Bits.Program.PacketGraph

#print axioms URMForestLift.Reduction.Summary.Bits.Program.PacketGraph.firstFree
#print axioms URMForestLift.Reduction.Summary.Bits.Program.PacketGraph.sameSchedule
#print axioms URMForestLift.Reduction.Summary.Bits.Program.PacketGraph.numbered
