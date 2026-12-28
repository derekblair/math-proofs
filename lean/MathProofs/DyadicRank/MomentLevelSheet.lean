import MathProofs.DyadicRank.MomentTwinMinimum

/-! One panel for a whole level. Canonicalization sees only the
retained arcs. A row can then be read at its representative, even
if that representative was chosen in another interval. -/
noncomputable section
namespace DyadicRank.MomentLevel
open Finset Sieve.Pinned
open Route (Input Panel height)
open MomentTwin (canonical_left canonical_valid findPrice probe probe_iff)
variable {n : ℕ}

structure Sheet (n : ℕ) where
  rowId : Fin n → Fin n
  store : Panel n

def Sheet.read (P : Sheet n) (x : Fin n) := Discovery.keys P.store (P.rowId x)

def Sheet.hit (P : Sheet n) (x y : Fin n) := probe P.store (P.rowId x) y

def pack (N : Input n) : Sheet n × ℕ :=
  let a := MomentTwin.discover N
  let b := Discovery.prepare N
  (⟨a.1.left,b.1⟩,a.2+b.2)

theorem read_pack (N : Input n) (x : Fin n) :
    ((pack N).1.read x).toFinset = (N x).toFinset := by
  have he := (MomentTwin.discover_spec N (Nat.le_refl (Arena.entries N))).1
  dsimp only [pack,Sheet.read]
  rw [he,(Discovery.keys_spec N _).2,← (canonical_valid N).1 x]

theorem hit_pack (N : Input n) (x y : Fin n) : (pack N).1.hit x y = true ↔ y ∈ N x := by
  have he := (MomentTwin.discover_spec N (Nat.le_refl (Arena.entries N))).1
  dsimp only [pack,Sheet.hit]
  rw [he,probe_iff,← List.mem_toFinset,← (canonical_valid N).1 x,List.mem_toFinset]

theorem label_pack (N : Input n) (x y : Fin n) :
    (pack N).1.rowId x = (pack N).1.rowId y ↔
      ((pack N).1.read x).toFinset = ((pack N).1.read y).toFinset := by
  rw [read_pack,read_pack]
  dsimp only [pack]
  rw [(MomentTwin.discover_spec N (Nat.le_refl (Arena.entries N))).1,canonical_left]

def packPrice (n e h : ℕ) := findPrice n e h + ((n+e)*(3*(h+1)+1)+n*(h+2))

theorem pack_bound (N : Input n) {e : ℕ} (h : Arena.entries N ≤ e) :
    (pack N).2 ≤ packPrice n e (Batch.bits n) := by
  have hc : (Discovery.prepare N).2 ≤
      (n+Arena.entries N)*Route.step n + n*(height n+2) := Discovery.prepare_cost N
  refine Nat.add_le_add (MomentTwin.discover_spec N h).2 (hc.trans ?_)
  have hd := MomentWidth.height_digits n
  unfold Route.step
  gcongr

end DyadicRank.MomentLevel
