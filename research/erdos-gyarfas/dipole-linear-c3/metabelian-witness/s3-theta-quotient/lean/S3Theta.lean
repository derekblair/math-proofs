import ThetaSubstitution
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Group

namespace S3Theta
open EGThetaInit

abbrev S := Equiv.Perm (Fin 3)
abbrev V := Bool × S

def mark (s t : S) (c : Fin 3) : S :=
  if c.val=0 then 1 else if c.val=1 then s else t

def edge (s t : S) (p q : V) : Prop :=
  p.1 ≠ q.1 ∧ ∃ c : Fin 3, q.2 = p.2 * (if p.1 then (mark s t c)⁻¹ else mark s t c)

def pA (s t : S) : List V := [(true,1),(false,s⁻¹),(true,s⁻¹*t)]
def pB (s t : S) : List V := [(true,s),(false,s*t⁻¹),(true,s*t⁻¹*s)]
def pC (s t : S) : List V := [(true,t),(false,t),(true,t*s)]
def start : V := (false,1)
def finish (s t : S) : V := (false,s⁻¹*t*s⁻¹)

def Trans (s : S) : Prop := s ≠ 1 ∧ s⁻¹ = s

def Table (s t : S) : Prop :=
  s*t⁻¹*s = s⁻¹*t*s⁻¹ ∧ t*s*t⁻¹ = s⁻¹*t*s⁻¹ ∧
  (start :: (pA s t ++ pB s t ++ pC s t ++ [finish s t])).Nodup

instance (s t : S) : Decidable (Table s t) := by unfold Table; infer_instance
instance (s : S) : Decidable (Trans s) := by unfold Trans; infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem theta_table : ∀ s t : S, Trans s → Trans t → s ≠ t → Table s t := by
  decide

def Rebase (s t : S) : Prop :=
  (Trans s ∧ Trans t ∧ s ≠ t) ∨
  (Trans s ∧ Trans (s⁻¹*t) ∧ s⁻¹ ≠ s⁻¹*t) ∨
  (Trans t ∧ Trans (t⁻¹*s) ∧ t⁻¹ ≠ t⁻¹*s)

instance (s t : S) : Decidable (Rebase s t) := by unfold Rebase; infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem rebase_table : ∀ s t : S, s*t ≠ t*s → Rebase s t := by
  decide

def Shape (E : V → V → Prop) : Prop :=
  ∃ (u v : V) (A B C : List V),
    A.length = 3 ∧ B.length = 3 ∧ C.length = 3 ∧
    Route E u A v ∧ Route E u B v ∧ Route E u C v ∧
    (u :: (A ++ B ++ C ++ [v])).Nodup

theorem up (s t : S) (i : Fin 3) (g : S) :
    edge s t (false,g) (true,g * mark s t i) :=
  ⟨by change false ≠ true; decide, i, rfl⟩

theorem down (s t : S) (i : Fin 3) (g : S) :
    edge s t (true,g) (false,g * (mark s t i)⁻¹) :=
  ⟨by change true ≠ false; decide,i,rfl⟩

theorem actual_transposition_theta (s t : S) (hs : Trans s) (ht : Trans t)
    (hneq : s ≠ t) : Shape (edge s t) := by
  obtain ⟨hB,hC,H⟩ := theta_table s t hs ht hneq
  refine ⟨start,finish s t,pA s t,pB s t,pC s t,rfl,rfl,rfl,?_,?_,?_,H⟩
  · change edge s t (false,1) (true,1) ∧
      edge s t (true,1) (false,s⁻¹) ∧
      edge s t (false,s⁻¹) (true,s⁻¹*t) ∧
      edge s t (true,s⁻¹*t) (false,s⁻¹*t*s⁻¹)
    exact ⟨by simpa [mark] using up s t 0 1,
      by simpa [mark] using down s t 1 1,
      by simpa [mark] using up s t 2 (s⁻¹),
      by simpa [mark] using down s t 1 (s⁻¹*t)⟩
  · change edge s t (false,1) (true,s) ∧
      edge s t (true,s) (false,s*t⁻¹) ∧
      edge s t (false,s*t⁻¹) (true,s*t⁻¹*s) ∧
      edge s t (true,s*t⁻¹*s) (false,s⁻¹*t*s⁻¹)
    exact ⟨by simpa [mark] using up s t 1 1,
      by simpa [mark] using down s t 2 s,
      by simpa [mark] using up s t 1 (s*t⁻¹),
      by simpa [mark,hB] using down s t 0 (s*t⁻¹*s)⟩
  · change edge s t (false,1) (true,t) ∧
      edge s t (true,t) (false,t) ∧
      edge s t (false,t) (true,t*s) ∧
      edge s t (true,t*s) (false,s⁻¹*t*s⁻¹)
    exact ⟨by simpa [mark] using up s t 2 1,
      by simpa [mark] using down s t 0 t,
      by simpa [mark] using up s t 1 t,
      by simpa [mark,hC] using down s t 2 (t*s)⟩

theorem route_map {E : V → V → Prop} {F : V → V → Prop} (f : V → V)
    (h : ∀ x y, E x y → F (f x) (f y))
    {x y : V} {p : List V} (r : Route E x p y) :
    Route F (f x) (p.map f) (f y) := by
  induction p generalizing x with
  | nil => exact h _ _ r
  | cons a p ih => exact ⟨h _ _ r.1, ih r.2⟩

theorem shape_map {E F : V → V → Prop} (f : V → V) (inj : Function.Injective f)
    (h : ∀ x y, E x y → F (f x) (f y)) (c : Shape E) : Shape F := by
  obtain ⟨x,y,a,b,c,ha,hb,hc,ea,eb,ec,hn⟩ := c
  exact ⟨f x,f y,a.map f,b.map f,c.map f,
    by simpa using ha,by simpa using hb,by simpa using hc,
    route_map f h ea,route_map f h eb,route_map f h ec,
    by simpa only [List.map_cons,List.map_append,List.map_nil] using hn.map inj⟩

def markSet (s t : S) (m : S) : Prop := m=1 ∨ m=s ∨ m=t

theorem edge_iff (s t : S) (p q : V) :
    edge s t p q ↔ p.1 ≠ q.1 ∧ ∃ m : S, markSet s t m ∧
      q.2 = p.2 * (if p.1 then m⁻¹ else m) := by
  constructor
  · rintro ⟨hp,c,hq⟩
    refine ⟨hp,mark s t c,?_,hq⟩
    by_cases h0 : c.val=0
    · exact Or.inl (if_pos h0)
    by_cases h1 : c.val=1
    · exact Or.inr (Or.inl (by simp only [mark,if_neg h0,if_pos h1]))
    · exact Or.inr (Or.inr (by simp only [mark,if_neg h0,if_neg h1]))
  · rintro ⟨hp,m,hm,hq⟩
    rcases hm with rfl | rfl | rfl
    · exact ⟨hp,0,by simpa [mark] using hq⟩
    · exact ⟨hp,1,by simpa [mark] using hq⟩
    · exact ⟨hp,2,by simpa [mark] using hq⟩

theorem shape_swap (s t : S) (h : Shape (edge t s)) : Shape (edge s t) := by
  apply shape_map id (fun _ _ h => h) _ h
  intro x y h'
  obtain ⟨hs,m,hm,he⟩ := (edge_iff t s x y).mp h'
  exact (edge_iff s t x y).mpr ⟨hs,m,
    by rcases hm with h | h | h
       · exact Or.inl h
       · exact Or.inr (Or.inr h)
       · exact Or.inr (Or.inl h),he⟩

def unrebase (s : S) (p : V) : V := (p.1,if p.1 then p.2 else p.2*s⁻¹)

theorem unrebase_inj (s : S) : Function.Injective (unrebase s) := by
  rintro ⟨u,g⟩ ⟨v,h⟩ he
  have h1 : u=v := congrArg Prod.fst he
  subst v
  have h2 := congrArg Prod.snd he
  cases u <;> simp [unrebase] at h2 <;> rw [h2]

theorem shape_unrebase (s t : S) (h : Shape (edge s⁻¹ (s⁻¹*t))) :
    Shape (edge s t) := by
  apply shape_map (unrebase s) (unrebase_inj s) _ h
  rintro ⟨u,x⟩ ⟨v,y⟩ he
  obtain ⟨hb,m,hm,hy⟩ := (edge_iff s⁻¹ (s⁻¹*t) _ _).mp he
  refine (edge_iff s t _ _).mpr ⟨hb,s*m,?_,?_⟩
  · rcases hm with rfl | rfl | rfl
    · exact Or.inr (Or.inl (mul_one s))
    · exact Or.inl (mul_inv_cancel s)
    · exact Or.inr (Or.inr (by group))
  · change u ≠ v at hb
    cases u <;> cases v <;> simp [unrebase] at hb hy ⊢
    · rw [hy]; group
    · rw [hy]; group

theorem generated_noncommuting (s t : S)
    (gen : Subgroup.closure ({s,t} : Set S) = ⊤) : s*t ≠ t*s := by
  intro h
  have hc : ∀ x ∈ ({s,t} : Set S), ∀ y ∈ ({s,t} : Set S), x*y=y*x := by
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact h
    · exact h.symm
    · rfl
  letI := Subgroup.closureCommGroupOfComm hc
  let a := Equiv.swap (0 : Fin 3) 1
  let b := Equiv.swap (1 : Fin 3) 2
  have hn : a*b ≠ b*a := by
    change Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
      Equiv.swap 1 2 * Equiv.swap 0 1
    decide
  let a' : Subgroup.closure ({s,t} : Set S) := ⟨a,by rw [gen]; trivial⟩
  let b' : Subgroup.closure ({s,t} : Set S) := ⟨b,by rw [gen]; trivial⟩
  exact hn (congrArg Subtype.val (mul_comm a' b'))

theorem theta_of_generating_marks (s t : S)
    (gen : Subgroup.closure ({s,t} : Set S) = ⊤) : Shape (edge s t) := by
  have H := rebase_table s t (generated_noncommuting s t gen)
  rcases H with h | h | h
  · exact actual_transposition_theta s t h.1 h.2.1 h.2.2
  · exact shape_unrebase s t (actual_transposition_theta _ _ (by
      refine ⟨?_,?_⟩
      · intro he; exact h.1.1 (by simpa using congrArg Inv.inv he)
      · simpa only [inv_inv] using h.1.2.symm) h.2.1 h.2.2)
  · apply shape_swap s t
    exact shape_unrebase t s (actual_transposition_theta _ _ (by
      refine ⟨?_,?_⟩
      · intro he; exact h.1.1 (by simpa using congrArg Inv.inv he)
      · simpa only [inv_inv] using h.1.2.symm) h.2.1 h.2.2)

#print axioms actual_transposition_theta
#print axioms theta_of_generating_marks
#print axioms theta_table
#print axioms rebase_table
end S3Theta

