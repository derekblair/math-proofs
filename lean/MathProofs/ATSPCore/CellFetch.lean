import MathProofs.ATSPCore.CellDecode
import MathProofs.ATSPCore.CellTree

/-! Fetch one dense record by a binary address. The decoder saturates at
the final slot. The bank and address word survive a read. -/
namespace ATSPCore.Build
open Cells
variable {B : Type} {k : ℕ}

abbrev FetchRoom (B : Type) (k : ℕ) :=
  (ℕ ⊕ Unit) ⊕ ℕ ⊕ (Fin (k+1) × B) ⊕ B

def addrRow (i : ℕ) : FetchRoom B k := .inl (.inl i)
def addrWord (w : ℕ) : List (FetchRoom B k) :=
  (List.range w).map fun i => .inr (.inl i)
def bank (j : Fin (k+1)) (b : B) : FetchRoom B k := .inr (.inr (.inl (j,b)))
def dest (b : B) : FetchRoom B k := .inr (.inr (.inr b))
def bounded (k j : ℕ) : Fin (k+1) := ⟨min j k, by omega⟩

def loadRow (bits : List B) (j : ℕ) : Cmd (FetchRoom B k) :=
  each bits fun b => copy (bank (bounded k j) b) (dest b)

def fetch (k w : ℕ) (bits : List B) : Cmd (FetchRoom B k) :=
  .seq (binaryCmd addrRow (.inl (.inr ())) k (addrWord w))
    (pickCmd addrRow (loadRow bits) 0 k)

theorem fetch_size (k w : ℕ) (bits : List B) :
    (fetch k w bits).size ≤ 2*k+1 + w*(4*k+2) + (k+1)*(2*bits.length+2) + 1 := by
  have h := size_binary (A := FetchRoom B k) addrRow (.inl (.inr ())) k (addrWord w)
  simp only [addrWord, List.length_map, List.length_range] at h
  have g := size_pick (A := FetchRoom B k) addrRow (loadRow bits) (B := 2*bits.length+1)
    k 0 (fun j _ _ => by simp [loadRow,copy])
  rw [Nat.add_assoc (2*bits.length) 1 1, show (1:ℕ)+1 = 2 by rfl] at g
  simp only [fetch,Cmd.size,addrWord]
  omega

theorem fetch_run [DecidableEq B] (w : ℕ) (bits : List B) (nd : bits.Nodup)
    (s : Store (FetchRoom B k)) :
    ∃ t u, Runs (fetch k w bits) s t u ∧ u ≤ k + w*(2*k) + bits.length + (k+1) ∧
      (∀ b ∈ bits, t (dest b) = s (bank (bounded k (Meter.number ((addrWord w).map s))) b)) ∧
      (∀ j b, t (bank j b) = s (bank j b)) ∧
      ∀ i, t (.inr (.inl i)) = s (.inr (.inl i)) := by
  let carry : FetchRoom B k := .inl (.inr ())
  have inj : ∀ i j, addrRow (B := B) (k := k) i = addrRow j → i = j := by simp [addrRow]
  have lanes : ∀ a ∈ addrWord w, Lane addrRow carry a := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨inj,fun _ => by simp [addrRow,carry],fun _ => by simp [addrRow],by simp [carry]⟩
  obtain ⟨r,u,run,hu,val,keep⟩ := binary_run k inj _ lanes s
  simp only [addrWord,List.length_map,List.length_range] at hu
  let n := Meter.number ((addrWord w).map s)
  obtain ⟨t,load,out,far⟩ := each_gates bits (fun _ x _ => x)
    (bank (bounded k n)) (bank (bounded k n)) dest nd
    (fun x _ y _ ne => by simp [dest,bank,ne]) r
  obtain ⟨d,hd,pick⟩ := pick_run addrRow (loadRow bits) n k 0 r t bits.length
    (Nat.zero_le _) (fun j _ hj => val j (by omega)) (by
      rw [loadRow, Nat.zero_add, show bounded k (min n k) = bounded k n from Fin.ext (by simp [bounded])]
      exact load)
  refine ⟨t,_,run.seq pick,by omega,fun b hb => ?_,fun j b => ?_,fun i => ?_⟩
  · rw [out b hb]
    exact keep _ (fun _ _ => by simp [addrRow,bank]) (by simp [carry,bank])
  · rw [far _ (fun _ _ => by simp [dest,bank])]
    exact keep _ (fun _ _ => by simp [addrRow,bank]) (by simp [carry,bank])
  · rw [far _ (fun _ _ => by simp [dest])]
    exact keep _ (fun _ _ => by simp [addrRow]) (by simp [carry])

end ATSPCore.Build
