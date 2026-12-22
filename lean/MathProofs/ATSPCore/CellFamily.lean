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

end ATSPCore.Build
