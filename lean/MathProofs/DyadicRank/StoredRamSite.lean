import MathProofs.DyadicRank.StoredRamStack
import MathProofs.DyadicRank.StoredDagSimple

/-! Read the actual adjoint array, multiply by the corresponding
converted input and return the canonical residue of each signed pin. -/
noncomputable section
namespace DyadicRank.StoredRam
open Cache.Slots (transfer)
open StoredJet (Site Program Implements scaled divisor)
open Sieve.Pinned (Rows weights entry)
open Tape.Formula (File slot initial)
open Tape.Ram (SimpleCode addrBits read)
open Tape.Words (regs)
variable {n p q b R : ℕ} {N : Fin n → List (Fin n)} {o : Order (Fin n)}

abbrev FileOf (P : Program n p) := File (Site n p) P.k

def opening (b : ℕ) (P : Program n p) :=
  fee b (addrBits (FileOf P)) P.code.length (Fintype.card (FileOf P))

def readCost (b : ℕ) (P : Program n p) :=
  2*transfer (addrBits (FileOf P)) b + Bits.productCost b

def run (b q : ℕ) (P : Program n p) (x : Site n p → ℕ) :=
  let u : FileOf P → ℕ := Sum.elim x (fun _ => 0)
  let y := execute q b P.code (slot (Site n p) P.k 0) u
  let point := fun i : Site n p =>
    let t := Bits.times b q (x i) b (read y.1 (Sum.inl i : FileOf P))
    (t.1,2*transfer (addrBits (FileOf P)) b+t.2)
  (point,y.2)

def Correct (q : ℕ) (N : Fin n → List (Fin n)) (P : Program n p) (w : Rows n p) :=
  let x := weights (ZMod q) w
  let u := initial P.k x
  let j := slot (Site n p) P.k 0
  ∀ i, x i * (Tape.stacked j P.code u).2.1 (.inl i) = (entry N w i.1 i.2 : ZMod q)

theorem run_correct [Fact q.Prime] {P : Program n p}
    (hs : SimpleCode P.code) (hq : q ≤ 2^b) (w : Rows n p) (h : Correct q N P w) :
    let y := run b q P (regs (weights (ZMod q) w))
    y.2 ≤ opening b P ∧ ∀ i, y.1 i = ((entry N w i.1 i.2 : ZMod q).val,readCost b P) := by
  let x := weights (ZMod q) w
  let u := initial P.k x
  let j := slot (Site n p) P.k 0
  have hu : (Sum.elim (regs x) (fun _ => 0) : FileOf P → ℕ) = regs u := by
    funext i
    cases i <;> simp [regs,u,initial]
  obtain ⟨hy,hc⟩ := execute_spec hq P.code hs j u
  change (run b q P (regs x)).2 ≤ _ ∧ ∀ i, (run b q P (regs x)).1 i =
    ((entry N w i.1 i.2 : ZMod q).val,readCost b P)
  simp only [run,hu]
  refine ⟨hc,fun i => ?_⟩
  have hv : x i * (Tape.stacked j P.code u).2.1 (.inl i) =
      (entry N w i.1 i.2 : ZMod q) := h i
  have ht := Bits.times_spec b hq (x i) ((Tape.stacked j P.code u).2.1 (.inl i))
  rw [hv] at ht
  rw [hy.read_val (.inl i)]
  simp only [regs,ht,readCost,Bits.productCost]

theorem run_spec [Fact q.Prime] {P : Program n p} (hn : ∀ x, x ∉ N x)
    (hg : q.Coprime (divisor o N)) (hP : Implements q o N R P)
    (hs : SimpleCode P.code) (hq : q ≤ 2^b) (w : Rows n p) :
    let y := run b q P (regs (weights (ZMod q) w))
    y.2 ≤ opening b P ∧ ∀ i, y.1 i = ((entry N w i.1 i.2 : ZMod q).val,readCost b P)
  := run_correct hs hq w (scaled hn hg hP w)

end DyadicRank.StoredRam
