import MathProofs.DyadicRank.PackedLayout

/-! Each head and each image node occupies one word. Its low field
identifies a cell in this source's node array. Its high field is a
bucket length in a head, and a vertex in a node. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Linked
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Packed (headWidth vertex_fit)
open Radix.PrimeTape (concatWord splitWord split_concat)
variable {n : ℕ}

abbrev Cell (n : ℕ) := Word (cursorWidth n + headWidth n)
abbrev Heads (n : ℕ) := Array (Cell n)

def cell (n d i : ℕ) : Cell n :=
  concatWord (narrow (cursorWidth n) d) (narrow (headWidth n) i)

def unpack (n : ℕ) (v : Cell n) :=
  let z := splitWord (cursorWidth n) (headWidth n) v
  (z.1.val,z.2.val)

theorem cell_width (n : ℕ) : cursorWidth n + headWidth n = 3*cursorWidth n := by
  unfold headWidth
  omega

theorem unpack_cell {d i : ℕ} (hd : d < 2^cursorWidth n) (hi : i < 2^headWidth n) :
    unpack n (cell n d i) = (d,i) := by
  simp only [unpack,cell,split_concat,narrow_ok _ _ hd,narrow_ok _ _ hi]

theorem unpack_zero (n : ℕ) : unpack n (cell n 0 0) = (0,0) :=
  unpack_cell (by positivity) (by positivity)

abbrev Node (n : ℕ) := { v : Cell n // (unpack n v).1 < n }
abbrev Nodes (n : ℕ) := Array (Node n)

def node (x : Fin n) (i : ℕ) : Node n :=
  ⟨cell n x.val i,by
    simp only [unpack,cell,split_concat,narrow_ok _ _ (x.isLt.trans (vertex_fit n))]
    exact x.isLt⟩

def decode (v : Node n) : Fin n × ℕ :=
  (⟨(unpack n v.val).1,v.property⟩,(unpack n v.val).2)

theorem decode_node (x : Fin n) {i : ℕ} (hi : i < 2^headWidth n) :
    decode (node x i) = (x,i) := by
  have he := unpack_cell (x.isLt.trans (vertex_fit n)) hi
  refine Prod.ext (Fin.ext ?_) ?_
  · exact congrArg Prod.fst he
  · have h := congrArg Prod.snd he
    exact h

def nodeAt (a : Nodes n) (i : ℕ) := a[i]?.map decode

theorem nodeAt_push (a : Nodes n) (i : ℕ) (v : Node n) :
    nodeAt (a.push v) i = if i = a.size then some (decode v) else nodeAt a i := by
  by_cases he : i = a.size <;> simp [nodeAt,Array.getElem?_push,he]

theorem ids_le {ys : List (Fin n)} (hd : ys.Nodup) : ys.length ≤ n := by
  rw [← List.toFinset_card_of_nodup hd]
  simpa only [Fintype.card_fin] using Finset.card_le_univ ys.toFinset

theorem pairs_fit {ts : List (Key n)} (hd : ts.Nodup) : ts.length < 2^headWidth n := by
  have hs : ts.length ≤ n*n := by
    rw [← List.toFinset_card_of_nodup hd]
    simpa only [Key,Fintype.card_prod,Fintype.card_fin] using Finset.card_le_univ ts.toFinset
  rw [headWidth,mul_comm 2,pow_mul]
  exact hs.trans_lt (by simpa only [pow_two] using Nat.pow_lt_pow_left (vertex_fit n) (by decide : 2 ≠ 0))

end DyadicRank.Sieve.Pinned.Discovery.Linked
