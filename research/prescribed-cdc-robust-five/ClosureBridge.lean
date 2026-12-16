import Tripod

namespace MarkedTreeCut

universe u
variable {L : Type u}

theorem cuts_reroot_once (σ : L → Bool) (x y z : Branch L) (n : Nat) :
    GluedRealizes σ x (.fork y z) n → GluedRealizes σ y (.fork x z) n := by
  rintro ⟨p,t,k,l,hx,hf,hn⟩
  cases hf with
  | @fork y₀ z₀ dy dz j m hy hz =>
    refine ⟨dy,t,j,_,hy,.fork hx hz t,?_⟩
    have a : mismatch p t = mismatch t p := by
      cases p <;> cases t <;> decide
    have b : mismatch dy t = mismatch t dy := by
      cases dy <;> cases t <;> decide
    omega

def Robust (x y : Branch L) : Prop :=
  ∀ (σ : L → Bool), (∃ i j, σ i ≠ σ j) →
    ∀ n, GluedRealizes σ x y n → 4 ≤ n

theorem robust_reroot (x y z : Branch L) :
    Robust x (.fork y z) ↔ Robust y (.fork x z) := by
  constructor
  · intro h σ hm n hn
    exact h σ hm n (cuts_reroot_once σ y x z n hn)
  · intro h σ hm n hn
    exact h σ hm n (cuts_reroot_once σ x y z n hn)

theorem cuts_swap (σ : L → Bool) (x y : Branch L) (n : Nat) :
    GluedRealizes σ x y n ↔ GluedRealizes σ y x n := by
  have h (p q : Bool) : mismatch p q = mismatch q p := by
    cases p <;> cases q <;> decide
  constructor <;> rintro ⟨a,b,k,l,hx,hy,hn⟩
  all_goals
    exact ⟨b,a,l,k,hy,hx,by rw [h b a,Nat.add_comm l k]; exact hn⟩

theorem robust_swap (x y : Branch L) : Robust x y ↔ Robust y x := by
  constructor <;> intro h σ hm n hn
  · exact h σ hm n ((cuts_swap σ x y n).mpr hn)
  · exact h σ hm n ((cuts_swap σ x y n).mp hn)

theorem branch_cuts_comm {σ : L → Bool} {x y : Branch L} {a : Bool} {n : Nat} :
    Realizes σ (.fork x y) a n → Realizes σ (.fork y x) a n := by
  intro w
  cases w with
  | @fork x₀ y₀ s t k l hx hy =>
    simpa only [Nat.add_comm (l + mismatch a t) (k + mismatch a s)] using
      (Realizes.fork hy hx a)

theorem robust_branch_comm (x y z : Branch L) :
    Robust x (.fork y z) ↔ Robust x (.fork z y) := by
  constructor <;> intro h σ hm n hn
  all_goals
    obtain ⟨a,b,k,l,hx,hy,rfl⟩ := hn
    exact h σ hm _ ⟨a,b,k,l,hx,branch_cuts_comm hy,rfl⟩

section Flow
universe v
variable {C : Type v} [AddCommGroup C] [DecidableEq L]

theorem zeroJoin_swap (x y : Branch L) :
    ZeroJoin x y C ↔ ZeroJoin y x C := by
  constructor <;> rintro ⟨c,f,g,hx,hy,he⟩
  all_goals
    exact ⟨c,g,f,hy,hx,(add_comm g f).trans he⟩

theorem branch_flow_comm {x y : Branch L} {a : C} {f : L → C} :
    Flow (.fork x y) a f → Flow (.fork y x) a f := by
  intro h
  cases h with
  | @fork x₀ y₀ a b f g hx hy hs =>
    have hba : b+a ≠ 0 := by rwa [add_comm]
    have j := Flow.fork hy hx hba
    rw [add_comm b a,add_comm g f] at j
    exact j

theorem zeroJoin_branch_comm (x y z : Branch L) :
    ZeroJoin x (.fork y z) C ↔ ZeroJoin x (.fork z y) C := by
  constructor <;> rintro ⟨c,f,g,hx,hy,he⟩
  all_goals
    exact ⟨c,f,g,hx,branch_flow_comm hy,he⟩

def Obstruction (x y : Branch L) (C : Type v) [AddCommGroup C] : Prop :=
  Robust x y ∧ ¬ZeroJoin x y C

theorem obstruction_swap (x y : Branch L) :
    Obstruction x y C → Obstruction y x C :=
  fun h => ⟨(robust_swap x y).mp h.1, fun h' => h.2 ((zeroJoin_swap x y).mpr h')⟩

theorem obstruction_rotate (htwo : ∀ c : C, c+c=0) (x y z : Branch L) :
    Obstruction x (.fork y z) C → Obstruction y (.fork x z) C :=
  fun h => ⟨(robust_reroot x y z).mp h.1,
    fun h' => h.2 ((reroot_iff htwo x y z).mpr h')⟩

theorem obstruction_rotate₂ (htwo : ∀ c : C, c+c=0) (x y z : Branch L) :
    Obstruction x (.fork y z) C → Obstruction z (.fork y x) C := by
  intro h
  have hs : Obstruction x (.fork z y) C :=
    ⟨(robust_branch_comm x y z).mp h.1,
      fun h' => h.2 ((zeroJoin_branch_comm x y z).mpr h')⟩
  have ht := obstruction_rotate htwo x z y hs
  exact ⟨(robust_branch_comm z x y).mp ht.1,
    fun h' => ht.2 ((zeroJoin_branch_comm z x y).mpr h')⟩

end Flow

variable (thin : Branch L → Prop)

def Birth (x : Branch L) : Prop :=
  ∃ a b, x = .fork a b ∧ thin a ∧ thin b ∧ ¬thin x

theorem birth_not_thin {x : Branch L} (h : Birth thin x) : ¬thin x := by
  obtain ⟨_,_,_,_,_,w⟩ := h
  exact w

/-- In a hypothetical obstruction, descend into rich children. A
first rich birth has a thin or first-rich-birth opposite half. -/
theorem find_birth_in_obstruction
    (legal : Branch L → Branch L → Prop)
    (swap : ∀ x y, legal x y → legal y x)
    (rotate : ∀ x y z, legal x (.fork y z) → legal y (.fork x z))
    (rotate₂ : ∀ x y z, legal x (.fork y z) → legal z (.fork y x))
    (leaf_thin : ∀ i, thin (.leaf i))
    (inherited_against_rich : ∀ a b z, legal (.fork a b) z →
      (¬thin a ∨ ¬thin b) → thin z)
    (x : Branch L) :
    ∀ y, legal x y → ¬thin x →
      ∃ a b c, legal (.fork a b) c ∧ Birth thin (.fork a b) ∧
        (thin c ∨ Birth thin c) := by
  classical
  induction x with
  | leaf i =>
    intro y _ hh
    exact (hh (leaf_thin i)).elim
  | fork a b ia ib =>
    intro y h hr
    by_cases ha : thin a
    · by_cases hb : thin b
      · refine ⟨a,b,y,h,⟨a,b,rfl,ha,hb,hr⟩,?_⟩
        by_cases hy : thin y
        · exact Or.inl hy
        · right
          cases y with
          | leaf i => exact (hy (leaf_thin i)).elim
          | fork c d =>
            have hh : ¬(¬thin c ∨ ¬thin d) :=
              fun hw => hr (inherited_against_rich c d _ (swap _ _ h) hw)
            exact ⟨c,d,rfl,by tauto,by tauto,hy⟩
      · exact ib (.fork a y) (rotate₂ y a b (swap _ _ h)) hb
    · exact ia (.fork y b) (rotate y a b (swap _ _ h)) ha

/-- The abstract all-size theorem, conditional only on local rich
propagation and the stated finite split certificate. `legal` is the
predicate that a split describes a robust, zero-flow-free tree. -/
theorem sparse_ghosts_rule_out_all_obstructions
    (legal : Branch L → Branch L → Prop) (size : Branch L → Nat)
    (swap : ∀ x y, legal x y → legal y x)
    (rotate : ∀ x y z, legal x (.fork y z) → legal y (.fork x z))
    (rotate₂ : ∀ x y z, legal x (.fork y z) → legal z (.fork y x))
    (leaf_thin : ∀ i, thin (.leaf i))
    (inherited_against_rich : ∀ a b z, legal (.fork a b) z →
      (¬thin a ∨ ¬thin b) → thin z)
    (fork_size : ∀ a b, size (.fork a b) ≤ 2*size a*size b)
    (finite_certificate : ∀ x y, legal x y →
      (thin x ∨ Birth thin x) → (thin y ∨ Birth thin y) →
      (thin x ∧ ¬thin y ∧ size x ≤ 8 ∧ 248 ≤ size y) ∨
      (thin y ∧ ¬thin x ∧ size y ≤ 8 ∧ 248 ≤ size x))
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
      (ht : thin arm) : size arm ≤ 8 ∧ 248 ≤ size (.fork lhs rhs) := by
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
  have small : 2*size a*size b ≤ 2*8*8 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1.1) h2.1
  have contradiction := Nat.le_trans h0.2 (Nat.le_trans (fork_size a b) small)
  omega

/-- A robust marked tree represented as a stem-glued pair has a
zero-flux coloring given the local rich facts and finite certificate.
No constraint limits the depth, shape or number of leaves of the pair. -/
theorem robust_has_flow_of_certificate
    {C : Type*} [AddCommGroup C] [DecidableEq L] (htwo : ∀ c : C, c+c=0)
    (size : Branch L → Nat) (leaf_thin : ∀ i, thin (.leaf i))
    (inherited_against_rich : ∀ a b z, Obstruction (.fork a b) z C →
      (¬thin a ∨ ¬thin b) → thin z)
    (fork_size : ∀ a b, size (.fork a b) ≤ 2*size a*size b)
    (finite_certificate : ∀ x y, Obstruction x y C →
      (thin x ∨ Birth thin x) → (thin y ∨ Birth thin y) →
      (thin x ∧ ¬thin y ∧ size x ≤ 8 ∧ 248 ≤ size y) ∨
      (thin y ∧ ¬thin x ∧ size y ≤ 8 ∧ 248 ≤ size x))
    (x y : Branch L) (rob : Robust x y) : ZeroJoin x y C := by
  classical
  by_contra hn
  exact sparse_ghosts_rule_out_all_obstructions thin (fun x y => Obstruction x y C)
    size obstruction_swap (obstruction_rotate htwo) (obstruction_rotate₂ htwo)
    leaf_thin inherited_against_rich fork_size finite_certificate x y ⟨rob,hn⟩

#print axioms cuts_reroot_once
#print axioms robust_reroot
#print axioms obstruction_swap
#print axioms obstruction_rotate
#print axioms obstruction_rotate₂
#print axioms find_birth_in_obstruction
#print axioms sparse_ghosts_rule_out_all_obstructions
#print axioms robust_has_flow_of_certificate

end MarkedTreeCut
