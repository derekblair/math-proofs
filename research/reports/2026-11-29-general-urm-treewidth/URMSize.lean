import URMReachable

namespace URMForestLift.Reduction.Summary.Bits.Program
open Finset URMChoice
variable {b n m : ℕ}

/-- Even redundant orientations, padding ranks, and impossible rows fit
in the bound. Count both dimensions, including dimension zero. -/
abbrev Candidates (b : ℕ) :=
  Σ n : Fin (3*b+1), Σ m : Fin (3*b+1), Row b n.val m.val

def forgetBounds (c : Candidates b) : State b := ⟨c.1.val,c.2.1.val,c.2.2⟩

theorem layer_bound (hn : n ≤ 3*b) (hm : m ≤ 3*b) :
    Fintype.card (Row b n m) ≤ (4*b+2)^(15*b) := by
  let d := 4*b+2
  have h2 : 2 ≤ d := by unfold d; omega
  have hv : b+n ≤ d := by unfold d; omega
  have hr : b+m+1 ≤ d := by unfold d; omega
  have e : Fintype.card (Row b n m) = (rows b n m).card := (card_univ).symm
  rw [e,rows_card]
  calc
    _ ≤ d^b * (d^b * ((d*d)^m * (d^m * d^(b+m)))) := by gcongr
    _ = d^(b+(b+((m+m)+(m+(b+m))))) := by simp only [mul_pow,pow_add]
    _ ≤ d^(15*b) := Nat.pow_le_pow_right (by omega) (by omega)

theorem candidates_bound (b : ℕ) : Fintype.card (Candidates b) ≤ (4*b+2)^(15*b+2) := by
  unfold Candidates
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _n : Fin (3*b+1), ∑ _m : Fin (3*b+1), (4*b+2)^(15*b) := by
      refine sum_le_sum fun i _ => ?_
      rw [Fintype.card_sigma]
      exact sum_le_sum fun j _ => layer_bound (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
    _ = (3*b+1)*((3*b+1)*(4*b+2)^(15*b)) := by simp
    _ ≤ (4*b+2)*((4*b+2)*(4*b+2)^(15*b)) := by gcongr <;> omega
    _ = (4*b+2)^(15*b+2) := by rw [pow_add]; ring

theorem table_length {R : Type} [CommRing R] (X : R) (t : Tree b) :
    (table (compile X t)).length ≤ (4*b+2)^(15*b+2) := by
  classical
  let xs := table (compile X t)
  have sub : (xs.map Prod.fst).toFinset ⊆ univ.image (@forgetBounds b) := by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    have h := table_good X t p hp
    exact mem_image.mpr ⟨⟨⟨p.1.1,Nat.lt_succ_of_le h.2.1⟩,
      ⟨p.1.2.1,Nat.lt_succ_of_le h.2.2.1⟩,p.1.2.2⟩,mem_univ _,rfl⟩
  have le := (card_le_card sub).trans card_image_le
  have nodup : (xs.map Prod.fst).Nodup := table_distinct (compile X t)
  rw [List.toFinset_card_of_nodup nodup,List.length_map,card_univ] at le
  exact le.trans (candidates_bound b)

theorem table_exponent {R : Type} [CommRing R] (X : R) (t : Tree b) :
    (table (compile X t)).length ≤ 2^((Nat.log 2 (b+1)+3)*(15*b+2)) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (b+1)
  have base : 4*b+2 ≤ 2^(Nat.log 2 (b+1)+3) := by
    rw [show Nat.log 2 (b+1)+3 = Nat.log 2 (b+1)+1+2 by omega,pow_add]
    omega
  rw [pow_mul]
  exact (table_length X t).trans (Nat.pow_le_pow_left base _)

/-- The two child occurrence blocks use at most six slots per bag
position in total. This counts all raw codes before filtering. -/
theorem codes_bound {T : Type} [Fintype T] [DecidableEq T]
    (hc : Fintype.card T ≤ 7*b+1) (S : Finset (Code T)) :
    S.card ≤ (7*b+2)^(7*b+1) := by
  apply (card_le_univ S).trans
  change Fintype.card (T → Fin (Fintype.card T + 1)) ≤ _
  rw [Fintype.card_fun,Fintype.card_fin]
  exact (Nat.pow_le_pow_left (by omega : Fintype.card T + 1 ≤ 7*b+2) _).trans
    (Nat.pow_le_pow_right (by omega) hc)

theorem pins_bound (a : Fin b → Bool) :
    Fintype.card {i : Fin b // a i = true} ≤ b := by
  simpa using Fintype.card_le_of_injective
    (fun i : {i : Fin b // a i = true} => i.val) Subtype.val_injective

theorem intro_domain_size (s : Row b n m) (hm : m ≤ 3*b) :
    Fintype.card (Introduce.Domain s) ≤ 7*b+1 := by
  change Fintype.card ({i : Fin b // s.1 i = true} ⊕ Option (Fin m)) ≤ _
  rw [Fintype.card_sum,Fintype.card_option,Fintype.card_fin]
  have := pins_bound s.1
  omega

theorem join_domain_size {j : ℕ} (s : Row b n m) (hm : m ≤ 3*b) (hj : j ≤ 3*b) :
    Fintype.card (Pins s.1 (Fin m ⊕ Fin j)) ≤ 7*b+1 := by
  change Fintype.card ({i : Fin b // s.1 i = true} ⊕ (Fin m ⊕ Fin j)) ≤ _
  simp only [Fintype.card_sum,Fintype.card_fin]
  have := pins_bound s.1
  omega

theorem intro_bound (s : Row b n m) (hm : m ≤ 3*b) :
    (Introduce.cells s).card ≤ (7*b+2)^(7*b+1) := by
  exact codes_bound (intro_domain_size s hm) _

theorem join_bound {k j : ℕ} (s : Row b n m) (t : Row b k j)
    (hm : m ≤ 3*b) (hj : j ≤ 3*b) :
    (RowJoin.orders s t).card ≤ (7*b+2)^(7*b+1) := by
  exact codes_bound (join_domain_size s hm hj) _

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.layer_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.candidates_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.table_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.table_exponent
#print axioms URMForestLift.Reduction.Summary.Bits.Program.codes_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.pins_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.intro_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.join_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.intro_domain_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.join_domain_size
