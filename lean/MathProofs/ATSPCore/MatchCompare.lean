import MathProofs.ATSPCore.MatchWidth

/-! Bit costs of one boundary test, signed comparison and tie-broken choice. -/
noncomputable section
namespace ATSPCore.Chip
open Finset Circuit
open scoped Classical
variable {X V : Type} {G H : Bank X} {b B k : ℕ} {s : X → State V}
  {w : X → Hungarian.Table V} {R U : X → Finset V}

def subCost (n k t : ℕ) := addCost n (addCost n k (t+1)) 1

lemma subtract {a d : X → ℤ} {n t : ℕ} (h : WordBits G k n a) (g : WordBits G t n d) :
    WordBits G (subCost n k t) n (fun x => a x - d x) := by
  have one : WordBits G 1 n (fun _ => 1) := fun i _ => Has.lit _ _
  have e : (fun x => a x + (-1 - d x) + 1) = (fun x => a x - d x) :=
    funext fun x => by omega
  exact e ▸ (h.add g.inv).add one

def slackCost (B : ℕ) := subCost (B+1) 0 (addCost (B+1) 0 0)
def cmpCost (B : ℕ) := subCost (B+1) (slackCost B) (slackCost B)

lemma slackBits (d : Data G b w R U) (r : Ready G B s) (e : V × V) :
    WordBits G (slackCost B) (B+1) (fun x => Hungarian.slack (w x) (s x).t e) :=
  subtract (d.read e.1 e.2) ((r.p _).add (r.q _))

variable [Fintype V]

lemma compareBits (d : Data G b w R U) (r : Ready G B s) (a : Small w s k)
    (room : k+4 ≤ B) (e f : V × V) : Has G (cmpCost B) (fun x =>
      Hungarian.slack (w x) (s x).t e < Hungarian.slack (w x) (s x).t f) :=
  ((subtract (slackBits d r e) (slackBits d r f)).negative
    (fun x => a.diff room x e f)).convert (fun _ => sub_neg)

def pivotCost (n B : ℕ) := electionCost (n*n) 4 (cmpCost B)

lemma pivotBits (d : Data G b w R U) (r : Ready G B s) (a : Small w s k)
    (room : k+4 ≤ B) (o : Option (V × V)) :
    Has G (pivotCost (Fintype.card V) B) (fun x => pivot (w x) (U x) (s x) = o) := by
  have h (e : V × V) : Has G 4 (fun x => e ∈ Hungarian.boundary (w x) (U x) (s x).t) := by
    have t := Has.input ((d.tag e.1 e.2).port none)
    have g := (r.left e.1).bin ((Has.input (d.col e.2)).bin (r.right e.2).neg And) And
    exact (g.bin t And).convert fun x => by
      simp [Hungarian.boundary,packed,Option.isSome_iff_ne_none]
  unfold pivotCost
  rw [← Fintype.card_prod]
  exact election (fun x e => e ∈ Hungarian.boundary (w x) (U x) (s x).t)
    (fun x => Hungarian.slack (w x) (s x).t) h (compareBits d r a room) o

lemma holderBits (r : Ready G B s) (i j : V) (o : Option V) :
    Has G (electionCost (Fintype.card V) 3 1) (fun x => holder (s x) i j = o) := by
  refine election (fun x u => u ∈ (s x).D.erase i ∧ (s x).t.alt i u = j)
    (fun _ _ => 0) ?_ (fun _ _ => Has.lit _ _) o
  intro u
  exact (((Has.lit _ (u ≠ i)).bin (r.row u) And).bin (r.alt i u j) And).convert
    (by simp)

end ATSPCore.Chip
