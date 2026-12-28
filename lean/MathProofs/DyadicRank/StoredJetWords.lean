import MathProofs.DyadicRank.StoredJetTape

/-! A single shared modular sweep. The feed prices input conversion
and final scaling at each site and the whole reverse stack once. -/
noncomputable section
namespace DyadicRank.StoredJet
open Sieve.Pinned (Role Rows weights entry convertWeight convertWeight_spec pointLimit)
open Tape.Words (gradient gradient_spec regs price)
open Tape.Formula (File slot initial)
open Radix
variable {n p M b L R : ℕ} {o : Order (Fin n)} {N : Fin n → List (Fin n)}

def evaluate (b q : ℕ) (P : Program n p) (x : Site n p → ℕ) :=
  let u : File (Site n p) P.k → ℕ := Sum.elim x (fun _ => 0)
  let y := gradient b q (slot (Site n p) P.k 0) P.code u
  (fun i => Bits.times b q (x i) b (y.1 (.inl i)),y.2)

theorem evaluate_spec {q : ℕ} [Fact q.Prime] {P : Program n p} (hn : ∀ x, x ∉ N x)
    (hg : q.Coprime (Sparse.common N (depth o) o.vertices))
    (hP : Implements q o N R P) (hq : q ≤ 2^b) (w : Rows n p) :
    let y := evaluate b q P (regs (weights (ZMod q) w))
    y.2 ≤ P.code.length*(3*price b) ∧
      ∀ i, y.1 i = ((entry N w i.1 i.2 : ZMod q).val,Bits.productCost b) := by
  let x := weights (ZMod q) w
  let u := initial P.k x
  let j := slot (Site n p) P.k 0
  have hu : (Sum.elim (regs x) (fun _ => 0) : File (Site n p) P.k → ℕ) = regs u := by
    funext i
    cases i <;> simp [regs,u,initial]
  obtain ⟨hy,hc⟩ := gradient_spec hq j P.code u
  change (evaluate b q P (regs x)).2 ≤ _ ∧ ∀ i, (evaluate b q P (regs x)).1 i =
    ((entry N w i.1 i.2 : ZMod q).val,Bits.productCost b)
  simp only [evaluate,hu]
  refine ⟨hc,fun i => ?_⟩
  change Bits.times b q (x i).val b ((gradient b q j P.code (regs u)).1 (.inl i)) = _
  have hv : x i * (Tape.stacked j P.code u).2.1 (.inl i) =
      (entry N w i.1 i.2 : ZMod q) := scaled hn hg hP w i
  rw [hy,← hv]
  exact Bits.times_spec b hq (x i) ((Tape.stacked j P.code u).2.1 (.inl i))

abbrev Family (n p : ℕ) := PrimeTape.Entry → Program n p

def feed (b M : ℕ) (P : Family n p) (w : Rows n p) : Joint.Feed (Site n p) Unit :=
  fun q _ =>
    let z := convertWeight b q.val M w
    let y := evaluate b q.val (P q) (fun j => (z j).1)
    ⟨fun j => ((y.1 j).1,(z j).2+(y.1 j).2),y.2,()⟩

theorem good {P : Family n p} (hn : ∀ x, x ∉ N x) (w : Rows n p)
    (hw : ∀ j, Sieve.small M (w j)) (q : PrimeTape.Entry)
    (hg : q.val.Coprime (Sparse.common N (depth o) o.vertices)) (hq : q.val ≤ 2^b)
    (hP : @Implements n p q.val ⟨q.property⟩ o N R (P q))
    (hl : (P q).code.length ≤ L) :
    Joint.Good (fun _ => True) (feed b M P w)
      (fun j => entry N w j.1 j.2) (L*(3*price b)) (pointLimit b M) q := by
  intro _ _
  letI : Fact q.val.Prime := ⟨q.property⟩
  have hx : (fun j => (convertWeight b q.val M w j).1) = regs (weights (ZMod q.val) w) :=
    funext fun j => congrArg Prod.fst (convertWeight_spec hq w hw j)
  obtain ⟨hc,he⟩ := evaluate_spec hn hg hP hq w
  simp only [feed,hx]
  refine ⟨trivial,hc.trans (Nat.mul_le_mul_right _ hl),fun j => ?_⟩
  exact ⟨congrArg Prod.fst (he j),(congrArg₂ Nat.add
    (congrArg Prod.snd (convertWeight_spec hq w hw j)) (congrArg Prod.snd (he j))).le⟩

end DyadicRank.StoredJet
