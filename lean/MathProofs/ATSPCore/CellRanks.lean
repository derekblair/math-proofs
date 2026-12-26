import MathProofs.ATSPCore.CellFamily

/-! Generate rank tables without a table per possible port count. -/
namespace ATSPCore.Build
open Cells Circuit Meter

def ranks (n q : ℕ) :=
  (List.range n).flatMap fun i => (List.finRange q).map fun b => bit b.val i

theorem ranks_length (n q : ℕ) : (ranks n q).length = n*q := by
  induction n with
  | zero => simp [ranks]
  | succ n ih =>
    unfold ranks at *
    simp [List.range_succ,ih,Nat.succ_mul]

theorem ranks_take (q : ℕ) {n m : ℕ} (h : n ≤ m) :
    (ranks m q).take (n*q) = ranks n q := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← ranks_length n q]
  unfold ranks
  rw [List.range_add,List.flatMap_append,List.take_left]

variable {I : Type} [DecidableEq I] [Fintype I] [Emit.Enum I]

theorem portBits_rank (q : ℕ) :
    portBits q (rank (J := I)) = ranks (Fintype.card I) q := by
  have e : (Emit.Enum.items I).map rank = List.range (Fintype.card I) := by
    apply List.ext_getElem (by simp [Emit.Enum.count])
    intro i hi _
    rw [List.getElem_map,List.getElem_range]
    exact Emit.Enum.nodup.idxOf_getElem i (by simpa using hi)
  change ((Emit.Enum.items I).product (List.finRange q)).map
    (fun x => bit x.2.val (rank x.1)) = _
  rw [ranks,← e,List.flatMap_map,List.product,List.map_flatMap]
  simp only [List.map_map,Function.comp_def]

/-- Last dimension before the requested bit becomes live,
encoded as a threshold index. The initial segment is unconditional. -/
def cutAt (len : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if len k ≤ i then k else cutAt len i k

variable (len : ℕ → ℕ) (k w : ℕ)

theorem cutAt_le (i : ℕ) : cutAt len i k ≤ k := by
  induction k with
  | zero => simp [cutAt]
  | succ k ih => rw [cutAt]; split <;> omega

theorem cutAt_spec (mono : Monotone len) (i j : ℕ) (hj : j ≤ k) (hi : i < len k) :
    len 0 > i ∨ cutAt len i k < j ↔ i < len j := by
  induction k with
  | zero => simp [show j = 0 by omega]
  | succ k ih =>
    rw [cutAt]
    split
    · have := mono (Nat.zero_le k)
      by_cases h : j ≤ k
      · have := mono h
        omega
      · rw [show j = k+1 by omega]
        omega
    · by_cases h : j ≤ k
      · exact ih h (by omega)
      · have := cutAt_le len k i
        rw [show j = k+1 by omega]
        omega

variable (data : List Bool)

def prefixGate (i : ℕ) (active old : Bool) :=
  if len 0 > i ∨ active then data[i]?.getD false else old

def prefixWriter : Cmd FamilyRoom :=
  .seq (binaryCmd addrRow (.inl (.inr ())) (k+1) (addrWord w))
    (each (List.range (len k)) fun i =>
      .gate (prefixGate len data i) (addrRow (cutAt len i k)) (output i) (output i))

theorem prefixWriter_size :
    (prefixWriter len k w data).size ≤ 2*(k+1)+1+w*(4*(k+1)+2)+2*len k+2 := by
  have h := size_binary (A := FamilyRoom) addrRow (.inl (.inr ())) (k+1) (addrWord w)
  simp only [addrWord,List.length_map,List.length_range] at h
  simp only [prefixWriter,Cmd.size,size_each_gate,List.length_range,addrWord]
  omega

theorem prefixWriter_uses {Q : FamilyRoom → Prop}
    (row : ∀ i ≤ k, Q (addrRow i)) (carry : Q (.inl (.inr ())))
    (word : ∀ i < w, Q (.inr (.inl i))) (out : ∀ i < len k, Q (output i)) :
    (prefixWriter len k w data).Uses Q := by
  refine ⟨uses_binary (fun i hi => row i (Nat.le_of_lt_succ hi)) carry _ ?_, uses_each.mpr ?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact word i (List.mem_range.mp hi)
  · intro i hi
    exact ⟨row _ (cutAt_le len k i),out _ (List.mem_range.mp hi),out _ (List.mem_range.mp hi)⟩

theorem prefixWriter_run (mono : Monotone len) (size : data.length = len k)
    (s : Store FamilyRoom) (j : ℕ) (hn : number ((addrWord w).map s) = j) (fit : j ≤ k) :
    ∃ t u, Runs (prefixWriter len k w data) s t u ∧ u ≤ k+1+w*(2*(k+1))+len k ∧
      (List.range (len j)).map (fun i => t (output i)) = data.take (len j) ∧
      (∀ i, t (.inr (.inl i)) = s (.inr (.inl i))) ∧
      (∀ i ≥ len j, t (output i) = s (output i)) ∧
      ∀ i ≤ k, t (addrRow i) = decide (i < j) := by
  let carry : FamilyRoom := .inl (.inr ())
  have inj : ∀ i j, addrRow (B := ℕ) (k := 0) i = addrRow j → i = j := by simp [addrRow]
  have lanes : ∀ a ∈ addrWord w, Lane addrRow carry a := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨inj,fun _ => by simp [addrRow,carry],fun _ => by simp [addrRow],by simp [carry]⟩
  obtain ⟨r,u,run,hu,val,keep⟩ := binary_run (k+1) inj _ lanes s
  rw [hn] at val
  simp only [addrWord,List.length_map,List.length_range] at hu
  obtain ⟨t,load,out,far⟩ := each_gates (List.range (len k)) (prefixGate len data)
    (fun i => addrRow (cutAt len i k)) output output List.nodup_range
    (fun i _ j _ ne => by simp [output,dest,ne,addrRow]) r
  have bound := mono fit
  have get (i : ℕ) (hi : i < len k) :
      t (output i) = if i < len j then data[i]?.getD false else r (output i) := by
    rw [out i (List.mem_range.mpr hi),prefixGate,val _ (Nat.lt_succ_of_le (cutAt_le len k i))]
    simp only [decide_eq_true_eq,cutAt_spec len k mono i j fit hi]
  refine ⟨t,_,run.seq load,by rw [List.length_range]; omega,?_,fun i => ?_,fun i hi => ?_,fun i hi => ?_⟩
  · apply List.ext_getElem (by simp [size,min_eq_left bound])
    intro i h _
    simp only [List.length_map,List.length_range] at h
    simp [get i (h.trans_le bound),h,List.getElem?_eq_getElem (show i < data.length by omega)]
  · rw [far _ (fun _ _ => by simp [output,dest])]
    exact keep _ (fun _ _ => by simp [addrRow]) (by simp [carry])
  · have eq := keep (output i) (fun _ _ => by simp [addrRow,output,dest]) (by simp [carry,output,dest])
    by_cases h : i < len k
    · simpa [get i h, Nat.not_lt.mpr hi] using eq
    rw [far _ (fun a ha => by
      have := List.mem_range.mp ha
      simp [output,dest,show a ≠ i by omega])]
    exact eq
  · rw [far _ (fun _ _ => by simp [output,dest,addrRow])]
    exact val i (by omega)

/-- Move a net past its variable-length table, keeping the decoder fixed. -/
def shiftOut (n : ℕ) : FamilyRoom → FamilyRoom
  | .inr (.inr (.inr i)) => output (n+i)
  | x => x

lemma shiftOut_inj (n : ℕ) : Function.Injective (shiftOut n) := by
  rintro (x|x|x|x) (y|y|y|y) <;> simp [shiftOut,output,dest]

variable (count : ℕ → ℕ) (q : ℕ) (nets : ℕ → List Bool)

def packWriter : Cmd FamilyRoom :=
  .seq (prefixWriter (fun j => count j*q) k w (ranks (count k) q))
    (pickCmd addrRow (fun j => (putBits (nets j)).rename (shiftOut (count j*q))) 0 k)

theorem packWriter_size (m : ℕ) (cap : ∀ j ≤ k, (nets j).length ≤ m) :
    (packWriter k w count q nets).size ≤
      2*(k+1)+1+w*(4*(k+1)+2)+2*(count k*q)+2+(k+1)*(2*m+2)+1 := by
  have g := size_pick (A := FamilyRoom) addrRow
    (fun j => (putBits (nets j)).rename (shiftOut (count j*q))) (B := 2*m+1)
    k 0 (fun j _ hj => by
      simp only [size_rename,putBits,size_each_gate,List.length_range]
      have := cap j (by omega)
      omega)
  rw [Nat.add_assoc (2*m) 1 1, show (1:ℕ)+1 = 2 by rfl] at g
  exact Nat.add_le_add (Nat.add_le_add (prefixWriter_size ..) g) (le_refl 1)

theorem packWriter_uses (m : ℕ) (cap : ∀ j ≤ k, count j*q+(nets j).length ≤ m)
    {Q : FamilyRoom → Prop} (row : ∀ i ≤ k, Q (addrRow i)) (carry : Q (.inl (.inr ())))
    (word : ∀ i < w, Q (.inr (.inl i))) (out : ∀ i < m, Q (output i)) :
    (packWriter k w count q nets).Uses Q := by
  refine ⟨prefixWriter_uses _ k w _ row carry word ?_,
    uses_pick k 0 (fun j _ hj => row j (by omega)) ?_⟩
  · intro i hi
    have := cap k le_rfl
    exact out i (by omega)
  · intro j _ hj
    apply uses_rename
    apply uses_each.mpr
    intro i hi
    have := cap j (by omega)
    have lt := List.mem_range.mp hi
    have ok := out (count j*q+i) (by omega)
    exact ⟨ok,ok,ok⟩

theorem packWriter_run (mono : Monotone count) (s : Store FamilyRoom) (j : ℕ)
    (hn : number ((addrWord w).map s) = j) (fit : j ≤ k) :
    ∃ t u, Runs (packWriter k w count q nets) s t u ∧
      u ≤ k+1+w*(2*(k+1))+count k*q+(nets j).length+(k+1) ∧
      (List.range (count j*q+(nets j).length)).map (fun i => t (output i)) =
        ranks (count j) q ++ nets j := by
  obtain ⟨r,u,run,time,headBits,_,_,row⟩ := prefixWriter_run (fun a => count a*q) k w
    (ranks (count k) q) (fun _ _ h => Nat.mul_le_mul_right q (mono h))
    (ranks_length ..) s j hn fit
  rw [ranks_take q (mono fit)] at headBits
  let n := count j*q
  obtain ⟨v,load,out,_⟩ := each_gates (List.range (nets j).length)
    (fun i _ _ => (nets j)[i]?.getD false) output output output List.nodup_range
    (fun i _ a _ ne => by simp [output,dest,ne]) (r ∘ shiftOut n)
  rw [List.length_range] at load
  obtain ⟨t,wr,get,far⟩ := load.rename (shiftOut_inj n) r (fun _ => rfl)
  obtain ⟨d,hd,pick⟩ := pick_run addrRow
    (fun a => (putBits (nets a)).rename (shiftOut (count a*q))) j k 0 r t (nets j).length
    (Nat.zero_le _) (fun a _ ha => row a (by omega)) (by
      rw [Nat.zero_add k,min_eq_left fit]
      exact wr)
  refine ⟨t,_,run.seq pick,by omega,?_⟩
  rw [List.range_add,List.map_append,List.map_map]
  congr 1
  · rw [← headBits]
    apply List.map_congr_left
    intro i hi
    have lt : i < n := List.mem_range.mp hi
    apply far
    rintro (x|x|x|x) <;> simp [shiftOut,output,dest]
    omega
  · apply List.ext_getElem (by simp)
    intro i _ hi
    have h : t (output (count j*q+i)) = v (output i) := get (output i)
    simp [h,out i (List.mem_range.mpr hi),List.getElem?_eq_getElem hi]

variable (n p b a : ℕ)

def testCount (j : ℕ) := Fintype.card (TestInput n p b j a)
def testGates (j : ℕ) := netBits (candCost n j a b) (candNet (Fin n) (Fin p) b j a)
def packedTest := packWriter k w (testCount n p b a) q (testGates n p b a)

theorem packedTest_size :
    (packedTest k w q n p b a).size ≤
      2*(k+1)+1+w*(4*(k+1)+2)+2*(testCount n p b a k*q)+2+
      (k+1)*(2*(testGates n p b a k).length+2)+1 := by
  apply packWriter_size
  intro j hj
  simp only [testGates,netBits_length,CandPin,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  unfold netSize candCost candBaseCost candSetCost candTypeCost distinctCost
  gcongr

theorem packedTest_uses {Q : FamilyRoom → Prop}
    (row : ∀ i ≤ k, Q (addrRow i)) (carry : Q (.inl (.inr ())))
    (word : ∀ i < w, Q (.inr (.inl i))) (out : ∀ i < testLength n p b a q k, Q (output i)) :
    (packedTest k w q n p b a).Uses Q := by
  apply packWriter_uses _ _ _ _ _ _ _ row carry word out
  intro j hj
  have h := test_cap k n p b a q j hj
  rw [testBits,numberedBits,List.length_append,portBits_length] at h
  exact h

theorem packedTest_run (s : Store FamilyRoom) (j : ℕ)
    (hn : number ((addrWord w).map s) = j) (fit : j ≤ k) :
    ∃ t u, Runs (packedTest k w q n p b a) s t u ∧
      u ≤ k+1+w*(2*(k+1))+testCount n p b a k*q+(testGates n p b a j).length+(k+1) ∧
      (List.range (testLength n p b a q j)).map (fun i => t (output i)) =
        testBits n p b a q j := by
  have mono : Monotone (testCount n p b a) := by
    intro x y h
    simp only [testCount,TestInput,CandPin,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    gcongr
  obtain ⟨t,u,r,h,e⟩ := packWriter_run k w _ q (testGates n p b a) mono s j hn fit
  refine ⟨t,u,r,h,?_⟩
  rw [testBits,numberedBits,portBits_rank]
  unfold testGates at e
  rw [netBits_length] at e
  exact e

theorem packedTest_unique (s : Store FamilyRoom) (j : ℕ)
    (hn : number ((addrWord w).map s) = j) (fit : j ≤ k)
    (bound : testCount n p b a j ≤ 2^q) :
    ∃ t u, Runs (packedTest k w q n p b a) s t u ∧
      u ≤ k+1+w*(2*(k+1))+testCount n p b a k*q+(testGates n p b a j).length+(k+1) ∧
      ∀ (enc : TestInput n p b j a → ℕ) (c : Net (TestInput n p b j a) (CandOut (Fin n))),
        (∀ i, enc i < 2^q) → c.ops.length ≤ candCost n j a b →
        ((List.range (testLength n p b a q j)).map (fun i => t (output i)) =
          numberedBits (candCost n j a b) q enc c ↔
          enc = rank ∧ c = candNet (Fin n) (Fin p) b j a) := by
  obtain ⟨t,u,r,h,e⟩ := packedTest_run k w q n p b a s j hn fit
  refine ⟨t,u,r,h,fun enc c he hc => ?_⟩
  rw [e]
  constructor
  · intro eq
    apply numbered_unique _ _ _ bound he hc _ eq.symm
    simpa only [Fintype.card_fin] using cand_size (Fin n) (Fin p) b j a
  · rintro ⟨rfl,rfl⟩
    rfl

end ATSPCore.Build
