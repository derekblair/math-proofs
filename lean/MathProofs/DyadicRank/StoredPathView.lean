import MathProofs.DyadicRank.StoredPathPanel
import MathProofs.DyadicRank.StoredPortsView

/-! Three operations on one root. Exact hits, empty rows and misses
all use the same field offsets. The return list comes from bank cells. -/
noncomputable section
namespace DyadicRank.StoredPath
open Route (Panel row height)
open StoredTrie (node probe)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n A p : ℕ} {s : Heap} {P : Panel n}

def lookup (A : ℕ) (m : Bank) (p : ℕ) (x : Fin n) := get A m (height n) x.val p

theorem lookup_spec (h : PanelAt A s P p) (x : Fin n) :
    let a := lookup A s.mem p x
    a.1.1 = (Route.fetch P x).1.isSome ∧ RowAt A s (row P x) a.1.2.1 a.1.2.2 ∧
      a.2 ≤ (height n+3)*node A := by
  obtain ⟨hi,hc⟩ := get_spec h x.val
  change Matches (RowAt A) s (Route.fetch P x).1 (lookup A s.mem p x).1 at hi
  dsimp only [row]
  cases he : (Route.fetch P x).1 with
  | none =>
    rw [he] at hi
    change (lookup A s.mem p x).1 = (false,0,0) at hi
    rw [hi]
    exact ⟨rfl,empty _ _ _,hc⟩
  | some r =>
    rw [he] at hi
    exact ⟨hi.1,hi.2,hc⟩

def edge (A : ℕ) (m : Bank) (p : ℕ) (x y : Fin n) :=
  let a := lookup A m p x
  let b := probe A m (height n) y.val a.1.2.1
  (if b.1 then 1 else 0,a.2+b.2)

theorem edge_spec (h : PanelAt A s P p) (x y : Fin n) :
    let z := edge A s.mem p x y
    z.1 = StoredStream.bit P x y ∧ z.2 ≤ (2*height n+4)*node A := by
  obtain ⟨_,hr,hc⟩ := lookup_spec h x
  obtain ⟨he,ht⟩ := StoredTrie.probe_spec (image hr.seen) (height n) y.val
  dsimp only [edge]
  rw [he,show 2*height n+4 = height n+3+(height n+1) by omega,Nat.add_mul]
  exact ⟨rfl,Nat.add_le_add hc ht⟩

def keys (A : ℕ) (m : Bank) (p : ℕ) (x : Fin n) :=
  let a := lookup A m p x
  let z := read A n m (n+1) a.1.2.2
  (z.1,a.2+z.2)

def perCell (A n : ℕ) := (height n+3)*node A+link A

theorem keys_spec (h : PanelAt A s P p) (x : Fin n) :
    let z := keys A s.mem p x
    z.1 = Route.keys P x ∧ z.2 ≤ (z.1.length+1)*perCell A n := by
  obtain ⟨_,hr,hc⟩ := lookup_spec h x
  dsimp only [keys]
  rw [read_spec hr.keys (Nat.lt_succ_of_le hr.len)]
  refine ⟨rfl,?_⟩
  dsimp only
  rw [Nat.succ_mul,perCell,Nat.mul_add]
  have hl : A+1 ≤ link A := by unfold link; omega
  omega

def view (n A : ℕ) (m : Bank) (p : ℕ) : StoredPorts.View n :=
  ⟨fun x => (keys A m p x).1,fun x => (lookup A m p x).1.1,
    fun x y => (edge A m p x y).1⟩

theorem view_eq (h : PanelAt A s P p) : view n A s.mem p = StoredPorts.view P := by
  simp only [view,StoredPorts.view,(keys_spec h _).1,(lookup_spec h _).1,(edge_spec h _ _).1]

end DyadicRank.StoredPath
