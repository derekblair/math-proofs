import MathProofs.ATSPCore.Chain
import MathProofs.ATSPCore.Ripple
import MathProofs.ATSPCore.ReachBits
import MathProofs.ATSPCore.OrderPorts

/-! Explicit gate lists for families of bounded reachability floods.
Each round is stored once and read by the next round. The universe,
seed and edge tests are expressions over the original ports. -/
namespace ATSPCore.Emit
open Circuit Finset

namespace Form
variable {I J α : Type}

/-- Disjunction over a list. The empty list is the constant false pin. -/
def anyIn (f : α → Form I) : List α → Form I
  | [] => low
  | i :: l => either (f i) (anyIn f l)

/-- Conjunction over a list. The empty list costs one constant gate. -/
def allIn (f : α → Form I) : List α → Form I
  | [] => neg low
  | i :: l => both (f i) (allIn f l)

def imp (a d : Form I) : Form I := gate (fun u v => !u || v) a d

def lit (c : Bool) : Form I := gate (fun _ _ => c) low low

def map (g : I → J) : Form I → Form J
  | low => low
  | port i => port (g i)
  | gate f a b => gate f (map g a) (map g b)

variable {x : I → Bool} {f : α → Form I} {k : ℕ}

@[simp] lemma val_anyIn (l : List α) :
    (anyIn f l).val x = true ↔ ∃ i ∈ l, (f i).val x = true := by
  induction l with
  | nil => simp [anyIn,val]
  | cons i l ih => simp [anyIn,either,val,ih]

lemma size_anyIn (h : ∀ i, (f i).size ≤ k) (l : List α) :
    (anyIn f l).size ≤ l.length*(k+1) := by
  induction l with
  | nil => simp [anyIn,size]
  | cons i l ih =>
    have := h i
    simp only [anyIn,either,size,List.length_cons,Nat.succ_mul]
    omega

@[simp] lemma val_allIn (l : List α) :
    (allIn f l).val x = true ↔ ∀ i ∈ l, (f i).val x = true := by
  induction l with
  | nil => simp [allIn,neg,val]
  | cons i l ih => simp [allIn,both,val,ih]

lemma size_allIn (h : ∀ i, (f i).size ≤ k) (l : List α) :
    (allIn f l).size ≤ l.length*(k+1)+1 := by
  induction l with
  | nil => simp [allIn,neg,size]
  | cons i l ih =>
    have := h i
    simp only [allIn,both,size,List.length_cons,Nat.succ_mul]
    omega

@[simp] lemma val_imp (a d : Form I) :
    (imp a d).val x = true ↔ (a.val x = true → d.val x = true) := by
  simp only [imp,val]
  cases a.val x <;> cases d.val x <;> decide

@[simp] lemma val_both (a d : Form I) :
    (both a d).val x = true ↔ a.val x = true ∧ d.val x = true := by
  simp [both,val]

@[simp] lemma val_either (a d : Form I) :
    (either a d).val x = true ↔ a.val x = true ∨ d.val x = true := by
  simp [either,val]

@[simp] lemma val_neg (a : Form I) : (neg a).val x = true ↔ ¬ a.val x = true := by
  simp [neg,val]

@[simp] lemma val_port (i : I) : (port i : Form I).val x = x i := rfl

@[simp] lemma val_low : (low : Form I).val x = false := rfl

@[simp] lemma val_lit (c : Bool) : (lit c : Form I).val x = c := rfl

@[simp] lemma size_lit (c : Bool) : (lit c : Form I).size = 1 := rfl

@[simp] lemma val_map (g : I → J) (y : J → Bool) (a : Form I) :
    (a.map g).val y = a.val (y ∘ g) := by
  induction a with
  | low => rfl
  | port i => rfl
  | gate f a b ia ib => simp [map,val,ia,ib]

@[simp] lemma size_imp (a d : Form I) : (imp a d).size = a.size + d.size + 1 := rfl
@[simp] lemma size_both (a d : Form I) : (both a d).size = a.size + d.size + 1 := rfl
@[simp] lemma size_either (a d : Form I) : (either a d).size = a.size + d.size + 1 := rfl
@[simp] lemma size_neg (a : Form I) : (neg a).size = a.size + 1 := rfl
@[simp] lemma size_port (i : I) : (port i : Form I).size = 0 := rfl
@[simp] lemma size_low : (low : Form I).size = 0 := rfl

@[simp] lemma size_map (g : I → J) (a : Form I) : (a.map g).size = a.size := by
  induction a with
  | low => rfl
  | port i => rfl
  | gate f a b ia ib => simp [map,size,ia,ib]

end Form

open Form

theorem assemble_length {I O : Type} [DecidableEq O] (f : O → Form I) (l : List O) :
    (assemble f l).ops.length = (l.map fun i => (f i).size).sum := by
  change (join f l).ops.length = _
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [join,extend,List.length_append,Form.length,ih,List.map_cons,List.sum_cons]

variable {J F K : Type} [DecidableEq F] [DecidableEq K] [Fintype F] [Fintype K]

/-- A family of floods. For each index the universe, seeds and edges are
given by expressions over the original ports. -/
structure Reach (J F K : Type) where
  U : F → K → Form J
  seed : F → K → Form J
  edge : F → K → K → Form J

namespace Reach
variable (s : Reach J F K) (of : Order F) (ok : Order K)

def start : Net J (F × K) :=
  assemble (fun p => both (s.U p.1 p.2) (s.seed p.1 p.2)) (of.pairs ok).items

/-- One round for node `p`: keep it, or enter it from a reached neighbour. -/
def step (p : F × K) : Form (J ⊕ (F × K)) :=
  either (port (.inr p)) (both ((s.U p.1 p.2).map .inl)
    (anyIn (fun j => both (port (.inr (p.1,j))) ((s.edge p.1 j p.2).map .inl)) ok.items))

def grow : Net (J ⊕ (F × K)) (F × K) := assemble (s.step ok) (of.pairs ok).items

/-- `r` rounds after the seeds. -/
def net (r : ℕ) : Net J (F × K) := Net.rounds (s.start of ok) (s.grow of ok) r

def area (x : J → Bool) (f : F) : Finset K := univ.filter fun k => (s.U f k).val x = true
def seeds (x : J → Bool) (f : F) (k : K) : Prop := (s.seed f k).val x = true
def arcs (x : J → Bool) (f : F) (j k : K) : Prop := (s.edge f j k).val x = true

theorem net_run (x : J → Bool) (r : ℕ) (f : F) (k : K) :
    (s.net of ok r).run x (f,k) = true ↔
      k ∈ flood (s.area x f) (s.seeds x f) (s.arcs x f) r := by
  induction r generalizing k with
  | zero =>
    change (s.start of ok).run x (f,k) = true ↔ _
    rw [start,run _ _ (of.pairs ok).full]
    simp [area,seeds,flood]
  | succ r ih =>
    rw [net,Net.rounds_run,← net,grow,run _ _ (of.pairs ok).full,step]
    simp only [val_either,val_both,val_port,Sum.elim_inr,val_map,val_anyIn,ih,flood,spread,
      mem_union,mem_filter]
    have e : (Sum.elim x ((s.net of ok r).run x) ∘ Sum.inl) = x := rfl
    simp only [e,area,arcs,mem_filter,mem_univ,true_and]
    constructor
    · rintro (h|⟨u,j,-,a,b⟩)
      · exact .inl h
      exact .inr ⟨u,j,a,b⟩
    rintro (h|⟨u,j,a,b⟩)
    · exact .inl h
    exact .inr ⟨u,j,ok.full j,a,b⟩

theorem net_length (r : ℕ) {cu cs ce : ℕ} (hu : ∀ f k, (s.U f k).size ≤ cu)
    (hs : ∀ f k, (s.seed f k).size ≤ cs) (he : ∀ f j k, (s.edge f j k).size ≤ ce) :
    (s.net of ok r).ops.length ≤
      Fintype.card F*Fintype.card K*(cu+cs+1) +
        r*(Fintype.card F*Fintype.card K*(cu+Fintype.card K*(ce+2)+2)) := by
  have a : (s.start of ok).ops.length ≤ Fintype.card F*Fintype.card K*(cu+cs+1) := by
    have t := count (f := fun p : F × K => both (s.U p.1 p.2) (s.seed p.1 p.2))
      (k := cu+cs+1) (of.pairs ok).items (fun p => by
        have := hu p.1 p.2
        have := hs p.1 p.2
        simp only [both,size]
        omega)
    rwa [Order.count,Fintype.card_prod] at t
  have g : (s.grow of ok).ops.length ≤
      Fintype.card F*Fintype.card K*(cu+Fintype.card K*(ce+2)+2) := by
    have t := count (f := s.step ok) (k := cu+Fintype.card K*(ce+2)+2) (of.pairs ok).items
      (fun p => by
        have := hu p.1 p.2
        have z := size_anyIn (f := fun j => both (port (Sum.inr (p.1,j) : J ⊕ (F × K)))
          ((s.edge p.1 j p.2).map Sum.inl)) (k := ce+1)
          (fun j => by
            have := he p.1 j p.2
            simp only [both,size,size_map]
            omega) ok.items
        rw [ok.count] at z
        simp only [step,either,both,size,size_map] at z ⊢
        have : Fintype.card K*(ce+1+1) = Fintype.card K*(ce+2) := rfl
        omega)
    rwa [Order.count,Fintype.card_prod] at t
  rw [net,Net.rounds_length]
  exact Nat.add_le_add a (Nat.mul_le_mul_left _ g)

/-- With as many rounds as there are nodes, the flood is complete. -/
theorem net_reach (x : J → Bool) (f : F) (k : K) :
    (s.net of ok (Fintype.card K)).run x (f,k) = true ↔
      k ∈ reach (s.area x f) (s.seeds x f) (s.arcs x f) := by
  rw [net_run,saturated _ _ _ (card_le_univ _)]

end Reach

end ATSPCore.Emit
