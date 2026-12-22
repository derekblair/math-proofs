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

def fetchAll (B : Type) [Fintype B] [Emit.Enum B] (k w : ℕ) :=
  fetch k w (Emit.Enum.items B)

theorem fetch_image [Fintype B] [Emit.Enum B] [DecidableEq B]
    (w : ℕ) (s : Store (FetchRoom B k)) (img : Fin (k+1) → B → Bool)
    (h : ∀ j b, s (bank j b) = img j b) (j : Fin (k+1))
    (hj : Meter.number ((addrWord w).map s) = j.val) :
    ∃ t u, Runs (fetchAll B k w) s t u ∧
      u ≤ k + w*(2*k) + Fintype.card B + (k+1) ∧
      (∀ b, t (dest b) = img j b) ∧ ∀ i b, t (bank i b) = img i b := by
  obtain ⟨t,u,run,time,out,keep,_⟩ := fetch_run w _ Emit.Enum.nodup s
  rw [Emit.Enum.count] at time
  refine ⟨t,u,run,time,fun b => ?_,fun i b => (keep i b).trans (h i b)⟩
  rw [out b (Emit.Enum.full _), hj, h]
  have e : bounded k j.val = j := Fin.ext (min_eq_left (by omega))
  rw [e]

theorem fetch_node {v r : ℕ} (w : ℕ) (p : Cmd (Fin r))
    (s : Store (FetchRoom (NodeBits v r) k))
    (h : ∀ j b, s (bank j b) = treeImage (k+1) v id p (j,b))
    (j : Fin (k+1)) (hj : Meter.number ((addrWord w).map s) = j.val)
    (n : Node (Fin r)) (hn : (nodes p)[j.val]? = some n) :
    ∃ t u, Runs (fetchAll (NodeBits v r) k w) s t u ∧
      u ≤ k + w*(2*k) + (5+4+3*r+v) + (k+1) ∧
      ∀ b, t (dest b) = nodeBits v id n b := by
  obtain ⟨t,u,run,time,out,_⟩ := fetch_image w s
    (fun i b => treeImage (k+1) v id p (i,b)) h j hj
  have hp : Fintype.card Pos = 3 := by decide
  simp only [NodeBits, Tag, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, hp] at time
  refine ⟨t,u,run,by omega,fun b => ?_⟩
  rw [out, treeImage, hn]

open Circuit Meter

theorem fetch_gate {I O : Type} [Fintype I] [DecidableEq I] [Emit.Enum I]
    (w : ℕ) (c : Net I O) (s : Store (FetchRoom (AtomSlot I (k+1)) k))
    (h : ∀ j b, s (bank j b) = image (k+1) c (codeOf (.inl (j,b))))
    (j : Fin (k+1)) (hj : number ((addrWord w).map s) = j.val)
    (op : Instruction I) (hop : c.ops[j.val]? = some op) :
    ∃ t u, Runs (fetchAll (AtomSlot I (k+1)) k w) s t u ∧
      u ≤ k + w*(2*k) + (5+2*(Fintype.card I+(k+1))) + (k+1) ∧
      ∀ b, t (dest b) = match b with
        | .inl _ => true
        | .inr (.inl (a,d)) => op.table a d
        | .inr (.inr (.inl x)) => addrOf op.a x
        | .inr (.inr (.inr x)) => addrOf op.b x := by
  obtain ⟨t,u,run,time,out,_⟩ := fetch_image w s
    (fun i b => image (k+1) c (codeOf (.inl (i,b)))) h j hj
  simp only [AtomSlot, AddressBits, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_unit] at time
  refine ⟨t,u,run,by omega,fun b => ?_⟩
  rw [out]
  rcases b with _ | ⟨a,d⟩ | x | x <;>
    simp [codeOf, image, hop, Meter.slotBits, Meter.line, address_eq]

theorem fetch_uses (k w : ℕ) (bits : List B) {Q : FetchRoom B k → Prop}
    (row : ∀ i < k, Q (addrRow i)) (carry : Q (.inl (.inr ())))
    (word : ∀ i < w, Q (.inr (.inl i))) (input : ∀ j b, Q (bank j b))
    (output : ∀ b, Q (dest b)) :
    (fetch k w bits).Uses Q := by
  refine ⟨uses_binary row carry _ ?_, uses_pick _ _ ?_ ?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact word i (List.mem_range.mp hi)
  · exact fun i _ hi => row i (by omega)
  · exact fun _ _ _ => uses_each.mpr fun _ _ => ⟨input _ _,input _ _,output _⟩

end ATSPCore.Build
