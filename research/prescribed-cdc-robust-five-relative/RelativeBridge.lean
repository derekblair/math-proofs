import ClosureBridge

namespace MarkedTreeCut
universe u v
variable {L : Type u} {C : Type v} [AddCommGroup C] [DecidableEq L]

def DemandJoin (x y : Branch L) (d : L → C) : Prop :=
  ∃ a : C, ProfileFits x y a d

theorem demand_swap (x y : Branch L) (d : L → C) :
    DemandJoin x y d ↔ DemandJoin y x d := by
  constructor <;> rintro ⟨a,f,g,hx,hy,hs⟩
  all_goals exact ⟨a,g,f,hy,hx,(add_comm g f).trans hs⟩

theorem demand_branches_comm (x y z : Branch L) (d : L → C) :
    DemandJoin x (.fork y z) d ↔ DemandJoin x (.fork z y) d := by
  constructor <;> rintro ⟨a,f,g,hx,hy,hs⟩
  all_goals exact ⟨a,f,g,hx,branch_flow_comm hy,hs⟩

/-- Same prescribed vertex demands, with no prescribed stem color.
Re-rooting transports the literal coloring, rather than selecting a
new palette so as to normalize the same physical stem. -/
theorem demand_rotate_iff (htwo : ∀ c : C, c+c=0) (x y z : Branch L)
    (d : L → C) :
    DemandJoin x (.fork y z) d ↔ DemandJoin y (.fork x z) d := by
  have rotate (i j k : Branch L) :
      DemandJoin i (.fork j k) d → DemandJoin j (.fork i k) d := by
    rintro ⟨a,f,g,hx,hy,he⟩
    cases hy with
    | @fork l r b c gb gc hb hc hbc =>
      have eb : (b+c)+c=b := by rw [add_assoc,htwo c,add_zero]
      have hn : (b+c)+c ≠ 0 := by rw [eb]; exact color_nonzero hb
      have hh : Flow (.fork i k) ((b+c)+c) (f+gc) := .fork hx hc hn
      rw [eb] at hh
      exact ⟨b,gb,f+gc,hb,hh,by simpa only [add_left_comm gb f gc] using he⟩
  exact ⟨rotate x y z,rotate y x z⟩

def DemandObstruction (x y : Branch L) (d : L → C) : Prop :=
  Robust x y ∧ ¬DemandJoin x y d

theorem demandObs_swap (x y : Branch L) (d : L → C) :
    DemandObstruction x y d → DemandObstruction y x d :=
  fun h => ⟨(robust_swap x y).mp h.1,fun q => h.2 ((demand_swap x y d).mpr q)⟩

theorem demandObs_rotate (htwo : ∀ c : C, c+c=0) (x y z : Branch L) (d : L → C) :
    DemandObstruction x (.fork y z) d → DemandObstruction y (.fork x z) d :=
  fun h => ⟨(robust_reroot x y z).mp h.1,fun q => h.2 ((demand_rotate_iff htwo x y z d).mpr q)⟩

theorem demandObs_rotate₂ (htwo : ∀ c : C, c+c=0) (x y z : Branch L) (d : L → C) :
    DemandObstruction x (.fork y z) d → DemandObstruction z (.fork y x) d := by
  intro h
  have p : DemandObstruction x (.fork z y) d :=
    ⟨(robust_branch_comm x y z).mp h.1,
      fun q => h.2 ((demand_branches_comm x y z d).mpr q)⟩
  have q := demandObs_rotate htwo x z y d p
  exact ⟨(robust_branch_comm z x y).mp q.1,
    fun h' => q.2 ((demand_branches_comm z x y d).mpr h')⟩

omit [DecidableEq L] in
theorem asymmetric_ghosts_rule_out_all_obstructions
    (thin : Branch L → Prop) (legal : Branch L → Branch L → Prop) (size : Branch L → Nat)
    (low high : Nat) (gap : 2*low*low < high)
    (swap : ∀ x y, legal x y → legal y x)
    (rotate : ∀ x y z, legal x (.fork y z) → legal y (.fork x z))
    (rotate₂ : ∀ x y z, legal x (.fork y z) → legal z (.fork y x))
    (leaf_thin : ∀ i, thin (.leaf i))
    (inherited_against_rich : ∀ a b z, legal (.fork a b) z →
      (¬thin a ∨ ¬thin b) → thin z)
    (fork_size : ∀ a b, size (.fork a b) ≤ 2*size a*size b)
    (finite_certificate : ∀ x y, legal x y →
      (thin x ∨ Birth thin x) → (thin y ∨ Birth thin y) →
      (thin x ∧ ¬thin y ∧ size x ≤ low ∧ high ≤ size y) ∨
      (thin y ∧ ¬thin x ∧ size y ≤ low ∧ high ≤ size x))
    (x y : Branch L) : ¬legal x y := by
  classical
  intro h
  have extract (w z : Branch L) (hw : legal w z) (ht : ¬thin w) :
      ∃ a b c, legal c (.fork a b) ∧ thin a ∧ thin b ∧ thin c := by
    obtain ⟨a,b,c,hm,hbirth,hc⟩ :=
      find_birth_in_obstruction thin legal swap rotate rotate₂ leaf_thin
        inherited_against_rich w z hw ht
    obtain ⟨aa,bb,ee,haa,hbb,hnot⟩ := hbirth
    cases ee
    have hc' : thin c := by
      rcases finite_certificate _ _ hm (Or.inr ⟨a,b,rfl,haa,hbb,hnot⟩) hc with hh|hh
      · exact (hnot hh.1).elim
      · exact hh.1
    exact ⟨a,b,c,swap _ _ hm,haa,hbb,hc'⟩
  have tripod : ∃ a b c, legal c (.fork a b) ∧ thin a ∧ thin b ∧ thin c := by
    by_cases hx : thin x
    · by_cases hy : thin y
      · rcases finite_certificate x y h (Or.inl hx) (Or.inl hy) with hu|hu
        · exact (hu.2.1 hy).elim
        · exact (hu.2.1 hx).elim
      · exact extract y x (swap _ _ h) hy
    · exact extract x y h hx
  obtain ⟨a,b,c,hc,ha,hb,hct⟩ := tripod
  have goodFork (lhs rhs arm : Branch L)
      (hs : legal arm (.fork lhs rhs)) (hl : thin lhs) (hr : thin rhs)
      (ht : thin arm) : size arm ≤ low ∧ high ≤ size (.fork lhs rhs) := by
    have hf : thin (.fork lhs rhs) ∨ Birth thin (.fork lhs rhs) := by
      by_cases hq : thin (.fork lhs rhs)
      · exact Or.inl hq
      · exact Or.inr ⟨lhs,rhs,rfl,hl,hr,hq⟩
    rcases finite_certificate _ _ hs (Or.inl ht) hf with he|he
    · exact ⟨he.2.2.1,he.2.2.2⟩
    · exact (he.2.1 ht).elim
  have h0 := goodFork a b c hc ha hb hct
  have h1 := goodFork c b a (rotate c a b hc) hct hb ha
  have h2 := goodFork a c b (rotate₂ c a b hc) ha hct hb
  have small : 2*size a*size b ≤ 2*low*low :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1.1) h2.1
  have contradiction := Nat.le_trans h0.2 (Nat.le_trans (fork_size a b) small)
  exact (Nat.not_le_of_lt gap) contradiction

theorem robust_has_demand_of_certificate
    (htwo : ∀ c : C, c+c=0) (d : L → C) (thin : Branch L → Prop)
    (size : Branch L → Nat) (leaf_thin : ∀ i, thin (.leaf i))
    (inherited_against_rich : ∀ a b z, DemandObstruction (.fork a b) z d →
      (¬thin a ∨ ¬thin b) → thin z)
    (fork_size : ∀ a b, size (.fork a b) ≤ 2*size a*size b)
    (finite_certificate : ∀ x y, DemandObstruction x y d →
      (thin x ∨ Birth thin x) → (thin y ∨ Birth thin y) →
      (thin x ∧ ¬thin y ∧ size x ≤ 8 ∧ 244 ≤ size y) ∨
      (thin y ∧ ¬thin x ∧ size y ≤ 8 ∧ 244 ≤ size x))
    (x y : Branch L) (rob : Robust x y) : DemandJoin x y d := by
  classical
  by_contra hn
  exact asymmetric_ghosts_rule_out_all_obstructions thin (fun a b => DemandObstruction a b d)
    size 8 244 (by decide) (fun a b => demandObs_swap a b d) (fun a b c => demandObs_rotate htwo a b c d)
    (fun a b c => demandObs_rotate₂ htwo a b c d) leaf_thin inherited_against_rich
    fork_size finite_certificate x y ⟨rob,hn⟩

#print axioms demand_rotate_iff
#print axioms asymmetric_ghosts_rule_out_all_obstructions
#print axioms robust_has_demand_of_certificate
end MarkedTreeCut
