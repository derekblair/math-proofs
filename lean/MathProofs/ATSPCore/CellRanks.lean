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
      ∀ i ≥ len j, t (output i) = s (output i) := by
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
  refine ⟨t,_,run.seq load,by rw [List.length_range]; omega,?_,fun i => ?_,fun i hi => ?_⟩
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
