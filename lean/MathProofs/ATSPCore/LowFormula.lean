import MathProofs.ATSPCore.Tagged
import MathProofs.ATSPCore.Ports

/-! Generate the strict exception detector directly. Test the sign
of F + K - w - 1 in a widened word to handle ties and negative costs. -/
namespace ATSPCore.Emit
open Circuit
variable {I O : Type} {b k n m : ℕ}

open Form
variable {V : Type}
abbrev BusIn (V I : Type) (b : ℕ) := Address V I b ⊕ V

def word (p : Fin (b+1) → O) (i : ℕ) : Form O :=
  port (p ⟨min i b,Nat.lt_succ_of_le (min_le_right ..)⟩)

lemma word_ok (x : O → Bool) (p : Fin (b+1) → O) {z : ℤ} (h : fits z b)
    (e : ∀ i, x (p i) = true ↔ digit z i.val) : Reads x (word p) z (b+3) 0 := by
  refine ⟨fun i _ => (e ⟨min i b,Nat.lt_succ_of_le (min_le_right ..)⟩).trans ?_,fun _ _ => le_rfl⟩
  change digit z (min i b) ↔ _
  rcases le_total i b with lo|hi
  · rw [min_eq_left lo]
  rw [min_eq_right hi]
  exact (sign h le_rfl).trans (sign h hi).symm

def below (b : ℕ) (u v : V) (i : I) : Form (BusIn V I b) :=
  let r : Bus (BusIn V I b) := word (b := b) fun j => Sum.inl (Sum.inr (Sum.inl (u,i),some j))
  let c : Bus (BusIn V I b) := word (b := b) fun j => Sum.inl (Sum.inr (Sum.inr (i,v),some j))
  let w : Bus (BusIn V I b) := word (b := b) fun j => Sum.inl (Sum.inl (u,v,j))
  neg (add (add r c) (fun j => neg (w j)) (b+2))

def check (b : ℕ) (u v : V) (i : I) : Form (BusIn V I b) :=
  gate (fun x y => !x || y) (port (.inl (.inr (.inl (u,i),none))))
    (gate (fun x y => !x || y) (port (.inl (.inr (.inr (i,v),none)))) (below b u v i))

theorem below_ok (a : Instance V I b) (S : Finset V) (u v : V) (i : I) :
    ((below b u v i).val (load (a,S)) = true ↔ a.w u v < a.N.F u i + a.N.K i v) ∧
    (below b u v i).size ≤ cmpCost b := by
  let x := load (a,S)
  have r := word_ok x (fun j => .inl (.inr (.inl (u,i),some j))) (a.row u i)
    (by intro j; simp [x,load,fields])
  have c := word_ok x (fun j => .inl (.inr (.inr (i,v),some j))) (a.col i v)
    (by intro j; simp [x,load,fields])
  have w := word_ok x (fun j => .inl (.inl (u,v,j))) (a.price u v)
    (by intro j; simp [x,load,fields])
  have t := (r.add c).add w.inv
  have lo : fits (a.N.F u i + a.N.K i v + (-1-a.w u v)) (b+2) := by
    have h₁ := a.row u i
    have h₂ := a.col i v
    have := a.price u v
    unfold fits at *
    rw [pow_add]
    norm_num
    omega
  constructor
  · have e := (t.bit (b+2) (by omega)).trans (sign lo le_rfl)
    unfold below
    simp only [neg,val,Bool.not_eq_true',Bool.eq_false_iff,ne_eq]
    unfold x at e
    simp only [neg] at e
    rw [e]
    omega
  have size := Nat.add_le_add_right (t.bound (b+2) (by omega)) 1
  apply size.trans
  simp only [cmpCost,addCost,zero_add]
  omega

theorem check_ok (a : Instance V I b) (S : Finset V) (u v : V) (i : I) :
    ((check b u v i).val (load (a,S)) = true ↔
      (a.N.emit u i → a.N.accept i v → a.w u v < a.N.F u i + a.N.K i v)) ∧
    (check b u v i).size ≤ cmpCost b + 2 := by
  obtain ⟨e,t⟩ := below_ok a S u v i
  constructor
  · simp only [check,val,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,e]
    simp [load,fields,imp_iff_not_or]
  simp only [check,size]
  omega

end ATSPCore.Emit
