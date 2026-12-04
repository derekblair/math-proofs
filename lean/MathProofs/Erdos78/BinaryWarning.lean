import Lean

namespace BinaryWarning

def sweep : Nat → (List Bool → Bool) → Bool
  | 0, f => f []
  | n+1, f => sweep n (fun x => f (false::x)) ^^ sweep n (fun x => f (true::x))

theorem sweep_congr (n : Nat) (f g : List Bool → Bool)
    (h : ∀ x, x.length=n → f x=g x) : sweep n f=sweep n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [sweep]
    rw [ih _ _ (fun x hx => h (false::x) (by simp [hx])),
      ih _ _ (fun x hx => h (true::x) (by simp [hx]))]

theorem sweep_false (n : Nat) : sweep n (fun _ => false)=false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sweep,ih]

theorem sweep_xor (n : Nat) (f g : List Bool → Bool) :
    sweep n (fun x => f x ^^ g x)=(sweep n f ^^ sweep n g) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [sweep,ih]
    generalize sweep n (fun x => f (false::x)) = a
    generalize sweep n (fun x => g (false::x)) = b
    generalize sweep n (fun x => f (true::x)) = c
    generalize sweep n (fun x => g (true::x)) = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

def Ignores (n i : Nat) (f : List Bool → Bool) : Prop :=
  ∀ x y, x.length=n → y.length=n → (∀ j, j≠i → x[j]?=y[j]?) → f x=f y

theorem sweep_ignores_false (n i : Nat) (f : List Bool → Bool)
    (hi : i<n) (h : Ignores n i f) : sweep n f=false := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      have he := sweep_congr n (fun x => f (false::x)) (fun x => f (true::x)) (by
        intro x hx
        apply h _ _ (by simp [hx]) (by simp [hx])
        intro j hj
        cases j with
        | zero => exact False.elim (hj rfl)
        | succ j => rfl)
      simp [sweep,he]
    | succ i =>
      have hc (b : Bool) : Ignores n i (fun x => f (b::x)) := by
        intro x y hx hy he
        apply h _ _ (by simp [hx]) (by simp [hy])
        intro j hj
        cases j with
        | zero => rfl
        | succ j =>
          exact he j (fun e => hj (congrArg Nat.succ e))
      have hi' : i<n := by omega
      simp only [sweep,ih i _ hi' (hc false),ih i _ hi' (hc true)]
      rfl

abbrev Monomial := List Nat
abbrev Polynomial := List Monomial

def term (m : Monomial) (x : List Bool) : Bool :=
  m.all (fun i => x[i]?.getD false)

def eval : Polynomial → List Bool → Bool
  | [], _ => false
  | m::p, x => term m x ^^ eval p x

def DegreeLE (p : Polynomial) (d : Nat) : Prop :=
  ∀ m, m∈p → m.length≤d

theorem missing_index (m : Monomial) (n : Nat) (hn : m.length<n) :
    ∃ i, i<n ∧ i∉m := by
  classical
  apply Classical.byContradiction
  intro h
  have hsub : List.range n ⊆ m := by
    intro i hi
    apply Classical.byContradiction
    exact fun hnot => h ⟨i,List.mem_range.mp hi,hnot⟩
  have hh := List.nodup_range.length_le_of_subset hsub
  simp at hh
  omega

theorem term_ignores (m : Monomial) (n i : Nat) (h : i∉m) :
    Ignores n i (term m) := by
  intro x y _ _ he
  induction m with
  | nil => rfl
  | cons j m ih =>
    have hj : j≠i := fun e => h (e ▸ List.mem_cons_self)
    have hm : i∉m := fun e => h (List.mem_cons_of_mem _ e)
    simp only [term,List.all_cons]
    rw [he j hj]
    exact congrArg (fun b => (y[j]?.getD false && b)) (ih hm)

theorem sweep_eval_false (n d : Nat) (p : Polynomial)
    (h : DegreeLE p d) (hn : d<n) : sweep n (eval p)=false := by
  induction p with
  | nil => exact sweep_false n
  | cons m p ih =>
    obtain ⟨i,hi,hm⟩ := missing_index m n (Nat.lt_of_le_of_lt (h m List.mem_cons_self) hn)
    have hbound : DegreeLE p d := fun a ha => h a (List.mem_cons_of_mem _ ha)
    change sweep n (fun x => term m x ^^ eval p x)=false
    rw [sweep_xor,sweep_ignores_false n i _ hi (term_ignores m n i hm),ih hbound]
    rfl

theorem eval_append (p q : Polynomial) (x : List Bool) :
    eval (p++q) x = (eval p x ^^ eval q x) := by
  induction p with
  | nil => simp [eval]
  | cons m p ih => simp [eval,ih]

theorem eval_monomial_mul (m : Monomial) (q : Polynomial) (x : List Bool) :
    eval (q.map (m++·)) x = (term m x && eval q x) := by
  induction q with
  | nil => simp [eval]
  | cons a q ih =>
    simp only [List.map_cons,eval,ih]
    have h : term (m++a) x = (term m x && term a x) := List.all_append
    rw [h]
    cases term m x <;> cases term a x <;> cases eval q x <;> rfl

def mul (p q : Polynomial) : Polynomial :=
  p.flatMap (fun m => q.map (m++·))

theorem eval_mul (p q : Polynomial) (x : List Bool) :
    eval (mul p q) x = (eval p x && eval q x) := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    simp only [mul,List.flatMap_cons,eval_append,eval_monomial_mul,eval]
    change ((term m x && eval q x) ^^ eval (mul p q) x) =
      ((term m x ^^ eval p x) && eval q x)
    rw [ih]
    cases term m x <;> cases eval p x <;> cases eval q x <;> rfl

theorem degree_mul {p q : Polynomial} {d e : Nat}
    (hp : DegreeLE p d) (hq : DegreeLE q e) : DegreeLE (mul p q) (d+e) := by
  intro m hm
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
  rw [←he,List.length_append]
  exact Nat.add_le_add (hp a ha) (hq b hb)

def indicator : List (Polynomial × Nat) → Polynomial
  | [] => [[]]
  | (p,_)::ps => mul ([]::p) (indicator ps)

def degreeBudget : List (Polynomial × Nat) → Nat
  | [] => 0
  | (_,d)::ps => d+degreeBudget ps

theorem indicator_degree (ps : List (Polynomial × Nat))
    (h : ∀ z, z∈ps → DegreeLE z.1 z.2) :
    DegreeLE (indicator ps) (degreeBudget ps) := by
  induction ps with
  | nil =>
    intro m hm
    have he : m=[] := by simpa [indicator] using hm
    simp [he,degreeBudget]
  | cons a ps ih =>
    obtain ⟨p,d⟩ := a
    apply degree_mul
    · intro m hm
      rcases List.mem_cons.mp hm with he|he
      · simp [he]
      · exact h (p,d) List.mem_cons_self m he
    · exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem eval_indicator_iff (ps : List (Polynomial × Nat)) (x : List Bool) :
    eval (indicator ps) x = true ↔ ∀ z, z∈ps → eval z.1 x = false := by
  induction ps with
  | nil => simp [indicator,eval,term]
  | cons a ps ih =>
    obtain ⟨p,d⟩ := a
    have h : eval ([]::p) x = ! eval p x := by
      change (true ^^ eval p x) = ! eval p x
      cases eval p x <;> rfl
    simp only [indicator,eval_mul,h,Bool.and_eq_true,Bool.not_eq_true',ih]
    exact ⟨fun ⟨hp,ht⟩ z hz => (List.mem_cons.mp hz).elim
      (fun he => he.symm ▸ hp) (ht z),
      fun ha => ⟨ha (p,d) List.mem_cons_self,fun z hz => ha z (List.mem_cons_of_mem _ hz)⟩⟩

theorem sweep_if_only_zero (n : Nat) (f : List Bool → Bool)
    (h : ∀ x, x.length=n → x≠List.replicate n false → f x=false) :
    sweep n f = f (List.replicate n false) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have h₀ : sweep n (fun x => f (false::x))=f (false::List.replicate n false) := by
      apply ih
      intro x hx hn
      apply h _ (by simp [hx])
      exact fun he => hn (List.cons.inj he).2
    have h₁ : sweep n (fun x => f (true::x))=false := by
      rw [sweep_congr n _ (fun _ => false) (fun x hx => h _ (by simp [hx]) (by simp [List.replicate_succ]))]
      exact sweep_false n
    simp [sweep,h₀,h₁,List.replicate_succ]

/-- The elementary characteristic-two Chevalley–Warning extension:
if the total degree budget is smaller than the number of variables and
zero is a common root, there is a second, nonzero common root. -/
theorem nonzero_common_root (n : Nat) (ps : List (Polynomial × Nat))
    (hdeg : ∀ z, z∈ps → DegreeLE z.1 z.2) (hbudget : degreeBudget ps<n)
    (hzero : ∀ z, z∈ps → eval z.1 (List.replicate n false)=false) :
    ∃ x : List Bool, x.length=n ∧ x≠List.replicate n false ∧
      ∀ z, z∈ps → eval z.1 x=false := by
  have hpar := sweep_eval_false n (degreeBudget ps) (indicator ps)
    (indicator_degree ps hdeg) hbudget
  apply Classical.byContradiction
  intro hnone
  have hother (x : List Bool) (hl : x.length=n) (hx : x≠List.replicate n false) :
      eval (indicator ps) x=false := by
    cases he : eval (indicator ps) x
    · rfl
    · exact False.elim (hnone ⟨x,hl,hx,(eval_indicator_iff ps x).mp he⟩)
  rw [sweep_if_only_zero n _ hother,(eval_indicator_iff ps _).mpr hzero] at hpar
  contradiction

#print axioms nonzero_common_root
#print axioms sweep_eval_false
end BinaryWarning
