import MathProofs.ATSPCore.CellFoldGen
import MathProofs.ATSPCore.CellTemplate
import MathProofs.ATSPCore.CellFetch
import MathProofs.ATSPCore.Unit

/-! One binary selector for variable-length images sharing a destination.
All alternatives count towards static size. Only the selected prefix is live. -/
namespace ATSPCore.Build
open Cells Circuit Meter

abbrev FamilyRoom := FetchRoom ℕ 0
abbrev output (i : ℕ) : FamilyRoom := dest i

def putBits (l : List Bool) : Cmd FamilyRoom :=
  each (List.range l.length) fun i =>
    .gate (fun _ _ => l[i]?.getD false) (output i) (output i) (output i)

def family (f : ℕ → List Bool) (k w : ℕ) : Cmd FamilyRoom :=
  .seq (binaryCmd addrRow (.inl (.inr ())) k (addrWord w))
    (pickCmd addrRow (fun j => putBits (f j)) 0 k)

variable (f : ℕ → List Bool) (k w : ℕ)

theorem family_size (m : ℕ) (cap : ∀ j ≤ k, (f j).length ≤ m) :
    (family f k w).size ≤ 2*k+1 + w*(4*k+2) + (k+1)*(2*m+2) + 1 := by
  have h := size_binary (A := FamilyRoom) addrRow (.inl (.inr ())) k (addrWord w)
  simp only [addrWord,List.length_map,List.length_range] at h
  have g := size_pick (A := FamilyRoom) addrRow (fun j => putBits (f j)) (B := 2*m+1)
    k 0 (fun j _ hj => by
      simp only [putBits,size_each_gate,List.length_range]
      have := cap j (by omega)
      omega)
  rw [Nat.add_assoc (2*m) 1 1, show (1:ℕ)+1 = 2 by rfl] at g
  simp only [family,Cmd.size,addrWord]
  omega

theorem family_uses (m : ℕ) (cap : ∀ j ≤ k, (f j).length ≤ m)
    {Q : FamilyRoom → Prop} (row : ∀ i < k, Q (addrRow i)) (carry : Q (.inl (.inr ())))
    (word : ∀ i < w, Q (.inr (.inl i))) (out : ∀ i < m, Q (output i)) :
    (family f k w).Uses Q := by
  refine ⟨uses_binary row carry _ ?_, uses_pick k 0 (fun j _ hj => row j (by omega)) ?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact word i (List.mem_range.mp hi)
  · intro j _ hj
    apply uses_each.mpr
    intro i hi
    have h := out i (Nat.lt_of_lt_of_le (List.mem_range.mp hi) (cap j (by omega)))
    exact ⟨h,h,h⟩

theorem family_run (s : Store FamilyRoom) (n : ℕ)
    (hn : number ((addrWord w).map s) = n) (fit : n ≤ k) :
    ∃ t u, Runs (family f k w) s t u ∧ u ≤ k + w*(2*k) + (f n).length + (k+1) ∧
      (List.range (f n).length).map (fun i => t (output i)) = f n ∧
      (∀ i, t (.inr (.inl i)) = s (.inr (.inl i))) ∧
      ∀ i ≥ (f n).length, t (output i) = s (output i) := by
  let carry : FamilyRoom := .inl (.inr ())
  have inj : ∀ i j, addrRow (B := ℕ) (k := 0) i = addrRow j → i = j := by simp [addrRow]
  have lanes : ∀ a ∈ addrWord w, Lane addrRow carry a := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨inj,fun _ => by simp [addrRow,carry],fun _ => by simp [addrRow],by simp [carry]⟩
  obtain ⟨r,u,run,hu,val,keep⟩ := binary_run k inj _ lanes s
  rw [hn] at val
  simp only [addrWord,List.length_map,List.length_range] at hu
  obtain ⟨t,load,out,far⟩ := each_gates (List.range (f n).length)
    (fun i _ _ => (f n)[i]?.getD false) output output output List.nodup_range
    (fun i _ j _ ne => by simp [output,dest,ne]) r
  rw [List.length_range] at load
  obtain ⟨d,hd,pick⟩ := pick_run addrRow (fun j => putBits (f j)) n k 0 r t (f n).length
    (Nat.zero_le _) (fun j _ hj => val j (by omega)) (by
      rw [Nat.zero_add k,min_eq_left fit]
      exact load)
  refine ⟨t,_,run.seq pick,by omega,?_,fun i => ?_,fun i hi => ?_⟩
  · apply List.ext_getElem (by simp)
    intro i _ hi
    simp [out i (List.mem_range.mpr hi),List.getElem?_eq_getElem hi]
  · rw [far _ (fun _ _ => by simp [output,dest])]
    exact keep _ (fun _ _ => by simp [addrRow]) (by simp [carry])
  · rw [far _ (fun j hj => by
      have := List.mem_range.mp hj
      simp [output,dest,show j ≠ i by omega])]
    exact keep _ (fun _ _ => by simp [addrRow,output,dest]) (by simp [carry,output,dest])

section Nets
variable {I O : Type} [DecidableEq I] [Fintype I] [Fintype O] [Emit.Enum I] [Emit.Enum O]

def executableBit (c : Net I O) : Code I O k → Bool
  | .inl (j,x) => match c.ops[j.val]? with
    | none => false
    | some op => gateBit op x
  | .inr (o,x) => addrOf (c.read o) x

def netBits (c : Net I O) :=
  (Emit.Enum.items (Atom I O k)).map fun a => executableBit k c (codeOf a)

theorem netBits_length (c : Net I O) :
    (netBits k c).length = netSize (Fintype.card I) (Fintype.card O) k := by
  rw [netBits,List.length_map,Emit.Enum.count,atom_count]

theorem netBits_unique {c d : Net I O} (hc : c.ops.length ≤ k) (hd : d.ops.length ≤ k)
    (eq : netBits k c = netBits k d) : c = d := by
  have ok (p : Net I O) (x : Code I O k) : executableBit k p x = image k p x := by
    rcases x with ⟨j,x⟩ | ⟨o,x⟩
    · simp only [executableBit,image]
      cases p.ops[j.val]? with
      | none => rfl
      | some op => exact gateBit_eq op x
    · exact (image_output p k o x).symm
  apply Meter.image_unique hc hd
  funext x
  have h := List.map_inj_left.mp eq (atomOf x) (Emit.Enum.full _)
  rwa [codeOf_atomOf,ok,ok] at h

end Nets

def unitChoice (add : Bool) (b : ℕ) : UnitNet b :=
  if add then plusNet b else leastNet b

def unitBits (add : Bool) (b : ℕ) := netBits (scalarGates b) (unitChoice add b)

def unitLength (b : ℕ) := netSize ((b+2)+(b+2)) (b+2) (scalarGates b)

theorem unitBits_length (add : Bool) (b : ℕ) : (unitBits add b).length = unitLength b := by
  simp [unitBits,netBits_length,unitLength,Circuit.Lane,Fintype.card_option]

def unitWriter (add : Bool) := family (unitBits add) k w

theorem unitWriter_run (add : Bool) (s : Store FamilyRoom) (b : ℕ)
    (hn : number ((addrWord w).map s) = b) (fit : b ≤ k) :
    ∃ t u, Runs (unitWriter k w add) s t u ∧ u ≤ k + w*(2*k) + unitLength b + (k+1) ∧
      ∀ c : UnitNet b, c.ops.length ≤ scalarGates b →
        ((List.range (unitLength b)).map (fun i => t (output i)) = netBits (scalarGates b) c ↔
          c = unitChoice add b) := by
  obtain ⟨t,u,run,time,bits,_⟩ := family_run (unitBits add) k w s b hn fit
  rw [unitBits_length] at time bits
  refine ⟨t,u,run,time,fun c hc => ?_⟩
  rw [bits]
  constructor
  · intro h
    apply netBits_unique _ hc _ h.symm
    cases add
    · exact (arithmetic b).minSize
    · exact (arithmetic b).addSize
  · rintro rfl
    rfl

end ATSPCore.Build
