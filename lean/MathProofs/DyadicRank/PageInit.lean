import MathProofs.DyadicRank.PageArray
import MathProofs.DyadicRank.NeighborCursor

/-! Generate the free numbers with the checked ascending cursor.
Fill the page array from one initialized template. The fill counts
a whole page per transfer, even for initially identical values. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Cache.Slots.Deferred (cursorWidth)
variable {n m : ℕ}

def numberPages (m : ℕ) : FreeStack m :=
  ⟨Neighbor.vertices (n := m) (fun (a : Array (Fin m)) i => a.push i)
    (Array.emptyWithCapacity m : Array (Fin m)),0⟩

private theorem numbers (xs : List (Fin m)) (a : Array (Fin m)) :
    (xs.foldl (fun (b : Array (Fin m)) i => b.push i) a).toList = a.toList ++ xs := by
  induction xs generalizing a with
  | nil => simp
  | cons i xs ih => rw [List.foldl_cons,ih]; simp

theorem numberPages_spec (m : ℕ) : Suffix (numberPages m) (List.finRange m) := by
  have he : (numberPages m).cells.toList = List.finRange m := by
    simp [numberPages,Neighbor.vertices_spec,numbers]
  have hs : (numberPages m).cells.size = m := by
    simpa using congrArg List.length he
  refine ⟨hs,by simp [numberPages],?_⟩
  intro j _
  change (numberPages m).cells[0+j]? = _
  rw [zero_add,← he]
  simp

def pageBits (n : ℕ) :=
  cursorWidth n * (5*(n*n)+n*n*n) + n*n + n*n*n + ticketBits n

theorem page_bits {a : Heap n} (ha : PageReady a) : bits a = pageBits n := by
  simpa [universal,Plan.H,Plan.A,capacity,pageBits] using ha.bits

def startup (n m : ℕ) :=
  let d := cursorWidth m
  setupFee n (universal n) + fillFee d (pageBits n) m + fillFee d d m + d

def makePages (n m : ℕ) : Option (Pages n m × ℕ) :=
  (provision n (universal n)).map fun z =>
    let d := cursorWidth m
    let r := fill z.1 d (pageBits n) m
    (⟨r.1,numberPages m⟩,z.2 + r.2 + fillFee d d m + d)

theorem makePages_spec (n m : ℕ) :
    ∃ s, makePages n m = some (s,startup n m) ∧ Inventory s (List.finRange m) := by
  obtain ⟨a,he,ha,hv⟩ := provision_spec (universal_ports n)
  let s : Pages n m := ⟨Array.replicate m a,numberPages m⟩
  have get (i : Fin m) : s.atPage i = a := by
    simp [s,Pages.atPage,Array.getElem?_replicate,i.isLt]
  refine ⟨s,?_,by simp [s],numberPages_spec m,List.nodup_finRange m,?_,?_⟩
  · simp only [makePages,he,Option.map_some,fill_eq a (cursorWidth m) (pageBits n) m (Packed.vertex_fit m),s,startup]
  · intro i
    rw [get]
    exact ha
  · intro i
    rw [get]
    exact iff_of_true ((page_empty ha).mpr (hv 0 Nat.one_pos)) (List.mem_finRange i)

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
