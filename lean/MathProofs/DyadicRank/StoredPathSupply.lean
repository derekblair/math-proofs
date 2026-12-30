import MathProofs.DyadicRank.StoredPathInstall
import MathProofs.DyadicRank.StoredDispatchPadded

/-! Pay for the actual requested row lengths in each candidate pool.
A row read includes a terminal null test. The old packet budget still
covers writing the recovered list and the subsequent head merge. -/
noncomputable section
namespace DyadicRank.StoredPath
open StoredDispatch (Source Covers)
open StoredHead (cells line)
open StoredIndex (address)
open StoredStream (sorted)
open StoredTrie (node)
open StoredPad (hostList)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {I : Type} {A p n : ℕ} {s : Heap} {P : Route.Panel n}
  {N : Route.Input n} {d : Bank}

theorem pool_le (hi : PanelAt A s P p) (f : I → Fin n) (is : List I) :
    (is.map fun i => (keys A s.mem p (f i)).2).sum ≤
      cells (fun i => (view n A s.mem p).keys (f i)) is * perCell A n := by
  induction is with
  | nil => simp [cells]
  | cons i is ih =>
    unfold cells at *
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.add_mul]
    refine Nat.add_le_add ?_ ih
    rw [line,List.length_append,List.length_map,List.length_singleton]
    exact (keys_spec hi (f i)).2

def scale (A : ℕ) := 3*node A+1

theorem source_le (hi : PanelAt A s P p) (x : Fin n) :
    (lookup A s.mem p x).2 ≤ (StoredStream.width n+1)*scale A := by
  have h : Route.height n+3 ≤ (StoredStream.width n+1)*3 := by
    change Route.height n+3 ≤ (Route.height n+1)*3
    omega
  unfold scale
  rw [Nat.mul_add,← Nat.mul_assoc]
  exact (lookup_spec hi x).2.2.trans ((Nat.mul_le_mul_right _ h).trans (Nat.le_add_right _ _))

theorem bit_le (hi : PanelAt A s P p) (x y : Fin n) :
    (edge A s.mem p x y).2 ≤ StoredStream.readRate n*scale A := by
  have h : 2*Route.height n+4 ≤ StoredStream.readRate n*3 := by
    change 2*Route.height n+4 ≤ 2*(Route.height n+1)*3
    omega
  unfold scale
  rw [Nat.mul_add,← Nat.mul_assoc]
  exact (edge_spec hi x y).2.trans ((Nat.mul_le_mul_right _ h).trans (Nat.le_add_right _ _))

def priced (A : ℕ) (f : Source n) : Source n := fun l L t =>
  let z := f l L t
  let k := cells (fun i : t => L i.val) (StoredPivot.order t)
  (z.1,z.2+k*perCell A n)

theorem priced_spec {q U : ℕ} [Fact q.Prime] {f : Source n} (hf : Covers N q U f) (A : ℕ) :
    Covers N q (U+perCell A n) (priced A f) := by
  intro l u t
  let R := fun i : t => Sparse.support N l u i.val
  obtain ⟨he,hc⟩ := hf l u t
  have hh := (StoredHead.cells_le R).trans (StoredHead.slots_le q R)
  refine ⟨he,?_⟩
  rw [Nat.mul_add]
  exact Nat.add_le_add hc (Nat.mul_le_mul_right _ hh)

def addr (n e : ℕ) := address (n+n) (e+2*n)
def source (n e : ℕ) (d : Bank) := priced (addr n e) (StoredDispatch.source n e d)
def rateAt (n e : ℕ) := StoredDispatch.packetRate n e + perCell (addr n e) (n+n)

theorem covers (a : Fin n) (hd : StoredDispatch.space n (Arena.entries N) ≤ d.size)
    (q : ℕ) [Fact q.Prime] :
    Covers (hostList N a) q (rateAt n (Arena.entries N)) (source n (Arena.entries N) d) :=
  priced_spec (StoredDispatch.covers a hd q) _

end DyadicRank.StoredPath
