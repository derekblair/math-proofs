import MathProofs.DyadicRank.StoredMeterTraversal
import MathProofs.DyadicRank.StoredPathPlan

/-! A fixed price per membership test suffices, independently of the
distribution of the probes among the recovered roots. -/
noncomputable section
namespace DyadicRank.StoredMeter
open StoredPath (Heap PanelAt)
open StoredIndex (address)
open Route (Input Panel height)
open StoredTrie (node)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p A q r : ℕ} [Fact q.Prime] {s : Heap}

def pairFee (A n : ℕ) := (2*height n+4)*node A
def maskFee (A n : ℕ) := (height n+3)*node A

def fee (A : ℕ) (z : Run n p) := z.binary*pairFee A n + z.filters*maskFee A n

def reserve (n e h p r : ℕ) :=
  n*h*r*(r+2)*pairFee (address n e) n + masks n e h p r*maskFee (address n e) n

theorem charge_le (o : Order (Fin n)) (N : Input n) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (z : Run n p) (hb : z.binary = requests q N (depth o) o.vertices)
    (hf : z.filters = StoredBuild.visits q N (StoredBuild.prepare N).1 p (depth o) o.vertices 0) :
    fee (address n (Arena.entries N)) z ≤ reserve n (Arena.entries N) (depth o) p r := by
  have h := requests_le (q := q) N _ _ o.nodup ha
  rw [o.covers,Finset.card_univ,Fintype.card_fin] at h
  rw [fee,hb,hf]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ h)
    (Nat.mul_le_mul_right _ (masks_le o N p ha))

def readPairs (A : ℕ) (m : Bank) (xs : List (ℕ × Fin n × Fin n)) :=
  (xs.map fun a => (StoredPath.edge A m a.1 a.2.1 a.2.2).2).sum

def readMasks (A : ℕ) (m : Bank) (ys : List (ℕ × Fin n)) :=
  (ys.map fun a => (StoredPath.lookup A m a.1 a.2).2).sum

theorem read_le (z : Run n p) (xs : List (ℕ × Fin n × Fin n)) (ys : List (ℕ × Fin n))
    (hx : ∀ a ∈ xs, ∃ P : Panel n, PanelAt A s P a.1)
    (hy : ∀ a ∈ ys, ∃ P : Panel n, PanelAt A s P a.1)
    (hi : xs.length ≤ z.binary) (hj : ys.length ≤ z.filters) :
    readPairs A s.mem xs + readMasks A s.mem ys ≤ fee A z := by
  have hp : readPairs A s.mem xs ≤ xs.length*pairFee A n := by
    unfold readPairs
    rw [← smul_eq_mul,← List.length_map (f := fun a : ℕ × Fin n × Fin n =>
      (StoredPath.edge A s.mem a.1 a.2.1 a.2.2).2)]
    apply List.sum_le_length_nsmul
    intro i h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    obtain ⟨P,hP⟩ := hx a ha
    exact (StoredPath.edge_spec hP _ _).2
  have hm : readMasks A s.mem ys ≤ ys.length*maskFee A n := by
    unfold readMasks
    rw [← smul_eq_mul,← List.length_map (f := fun a : ℕ × Fin n =>
      (StoredPath.lookup A s.mem a.1 a.2).2)]
    apply List.sum_le_length_nsmul
    intro i h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    obtain ⟨P,hP⟩ := hy a ha
    exact (StoredPath.lookup_spec hP _).2.2
  exact Nat.add_le_add (hp.trans (Nat.mul_le_mul_right _ hi))
    (hm.trans (Nat.mul_le_mul_right _ hj))

end DyadicRank.StoredMeter
