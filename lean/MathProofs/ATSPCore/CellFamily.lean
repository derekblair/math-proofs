import MathProofs.ATSPCore.TypedSmallGates
import MathProofs.ATSPCore.Pivot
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

theorem unit_cap (add : Bool) (j : ℕ) (hj : j ≤ k) :
    (unitBits add j).length ≤ unitLength k := by
  rw [unitBits_length]
  unfold unitLength netSize scalarGates minCost sumCost lessCost addCost
  gcongr

theorem unitWriter_size (add : Bool) :
    (unitWriter k w add).size ≤ 2*k+1 + w*(4*k+2) + (k+1)*(2*unitLength k+2) + 1 :=
  family_size _ k w _ (unit_cap k add)

section Commands
variable {A : Type} {r : ℕ}

def treeBits (v : ℕ) (p : Cmd (Fin r)) :=
  (Emit.Enum.items (TCode k v r)).map (treeImage k v id p)

theorem treeBits_length (v : ℕ) (p : Cmd (Fin r)) :
    (treeBits k v p).length = treeCount r k v := by
  rw [treeBits,List.length_map,Emit.Enum.count,tree_count]

theorem treeBits_unique (v : ℕ) {p q : Cmd (Fin r)} (hp : p.size ≤ k) (hq : q.size ≤ k)
    (ht : p.top ≤ 2^v) (hu : q.top ≤ 2^v) (eq : treeBits k v p = treeBits k v q) :
    p = q :=
  image_unique (lay := id) (fun _ _ _ a _ => ⟨a,rfl⟩)
    (fun _ _ _ a _ => ⟨a,rfl⟩) hp hq ht hu
    (funext fun x => List.map_inj_left.mp eq x (Emit.Enum.full _))

variable (room slots width : ℕ → ℕ) (shape : ℕ → Cmd A)
  (loc : (j : ℕ) → A → Fin (room j)) (dim : ℕ → ℕ → ℕ)

def commandBits (j : ℕ) :=
  treeBits (slots j) (width j) (instantiateCmd (loc j) (dim j) (shape j))

theorem command_run (s : Store FamilyRoom) (n : ℕ)
    (hn : number ((addrWord w).map s) = n) (fit : n ≤ k)
    (hs : (shape n).size ≤ slots n) (hd : ∀ i < (shape n).top, dim n i < 2^(width n)) :
    ∃ t u, Runs (family (commandBits room slots width shape loc dim) k w) s t u ∧
      u ≤ k + w*(2*k) + treeCount (room n) (slots n) (width n) + (k+1) ∧
      ∀ q : Cmd (Fin (room n)), q.size ≤ slots n → q.top ≤ 2^(width n) →
        ((List.range (treeCount (room n) (slots n) (width n))).map (fun i => t (output i)) =
          treeBits (slots n) (width n) q ↔ q = instantiateCmd (loc n) (dim n) (shape n)) := by
  obtain ⟨t,u,run,time,bits,_⟩ := family_run (commandBits room slots width shape loc dim)
    k w s n hn fit
  unfold commandBits at time bits
  rw [treeBits_length] at time bits
  refine ⟨t,u,run,time,fun q hq ht => ?_⟩
  rw [bits]
  refine ⟨fun h => treeBits_unique _ _ hq ?_ ht (template_top _ _ _ hd) h.symm,?_⟩
  · rw [← nodes_length,template_nodes,List.length_map,nodes_length]
    exact hs
  · rintro rfl
    rfl
end Commands

section Ports
variable {I O : Type} [DecidableEq I] [Fintype I] [Fintype O] [Emit.Enum I] [Emit.Enum O]

def portBits (q : ℕ) (enc : I → ℕ) :=
  (Emit.Enum.items (I × Fin q)).map fun x => bit x.2.val (enc x.1)

omit [DecidableEq I] in
theorem portBits_length (q : ℕ) (enc : I → ℕ) :
    (portBits q enc).length = Fintype.card I * q := by
  simp [portBits,Emit.Enum.count]

theorem rank_injection : Function.Injective (rank (J := I)) :=
  fun i _ h => (List.idxOf_inj (Emit.Enum.full i)).mp h

def numberedBits (q : ℕ) (enc : I → ℕ) (c : Net I O) := portBits q enc ++ netBits k c

theorem numbered_unique (q : ℕ) (enc : I → ℕ) {c d : Net I O}
    (bound : Fintype.card I ≤ 2^q) (he : ∀ i, enc i < 2^q)
    (hc : c.ops.length ≤ k) (hd : d.ops.length ≤ k)
    (h : numberedBits k q enc c = numberedBits k q rank d) :
    enc = rank ∧ c = d := by
  have len : (portBits q enc).length = (portBits q (rank (J := I))).length := by
    rw [portBits_length,portBits_length]
  have e := List.append_inj_left h len
  refine ⟨funext fun i => ?_,netBits_unique k hc hd (List.append_inj_right h len)⟩
  have hi := List.idxOf_lt_length_of_mem (Emit.Enum.full i)
  rw [Emit.Enum.count] at hi
  apply eq_of_bits (he i) (hi.trans_le bound)
  intro b hb
  exact List.map_inj_left.mp e (i,⟨b,hb⟩) (Emit.Enum.full _)

end Ports

abbrev TestInput (n p b j a : ℕ) := CandPin (Fin n) (Fin p) b j a

def testBits (n p b a q j : ℕ) :=
  numberedBits (candCost n j a b) q rank (candNet (Fin n) (Fin p) b j a)

def testLength (n p b a q j : ℕ) :=
  let inputs := Fintype.card (TestInput n p b j a)
  inputs*q + netSize inputs (Fintype.card (CandOut (Fin n))) (candCost n j a b)

theorem testBits_length (n p b a q j : ℕ) :
    (testBits n p b a q j).length = testLength n p b a q j := by
  rw [testBits,numberedBits,List.length_append,portBits_length,netBits_length]
  rfl

def testWriter (n p b a q : ℕ) := family (testBits n p b a q) k w

theorem test_cap (n p b a q j : ℕ) (hj : j ≤ k) :
    (testBits n p b a q j).length ≤ testLength n p b a q k := by
  rw [testBits_length]
  simp only [testLength,TestInput,CandPin,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  unfold netSize candCost candBaseCost candSetCost candTypeCost distinctCost
  gcongr

theorem testWriter_size (n p b a q : ℕ) :
    (testWriter k w n p b a q).size ≤
      2*k+1 + w*(4*k+2) + (k+1)*(2*testLength n p b a q k+2) + 1 :=
  family_size _ k w _ (test_cap k n p b a q)

theorem testWriter_run (n p b a q j : ℕ) (s : Store FamilyRoom)
    (hn : number ((addrWord w).map s) = j) (fit : j ≤ k)
    (bound : Fintype.card (TestInput n p b j a) ≤ 2^q) :
    ∃ t u, Runs (testWriter k w n p b a q) s t u ∧
      u ≤ k + w*(2*k) + testLength n p b a q j + (k+1) ∧
      ∀ (enc : TestInput n p b j a → ℕ) (c : Net (TestInput n p b j a) (CandOut (Fin n))),
        (∀ i, enc i < 2^q) → c.ops.length ≤ candCost n j a b →
        ((List.range (testLength n p b a q j)).map (fun i => t (output i)) =
          numberedBits (candCost n j a b) q enc c ↔
          enc = rank ∧ c = candNet (Fin n) (Fin p) b j a) := by
  obtain ⟨t,u,run,time,bits,_⟩ := family_run (testBits n p b a q) k w s j hn fit
  rw [testBits_length] at time bits
  refine ⟨t,u,run,time,fun enc c he hc => ?_⟩
  rw [bits]
  constructor
  · intro h
    apply numbered_unique _ _ _ bound he hc _ h.symm
    simpa only [Fintype.card_fin] using cand_size (Fin n) (Fin p) b j a
  · rintro ⟨rfl,rfl⟩
    rfl

end ATSPCore.Build
