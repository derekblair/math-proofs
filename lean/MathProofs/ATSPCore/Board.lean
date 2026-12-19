import MathProofs.ATSPCore.Routing
import MathProofs.ATSPCore.Word

/-! The first component of each pending pair is a path's original
exit. The second is its current row. Only the first pair can change
before the next sink is read. -/
noncomputable section
namespace ATSPCore.Packing
open Finset
open scoped Classical
variable {V I : Type} {D Q T : Finset V} {x y s : V}
  {l : List (V × V)} {g f : V → V} {N : Network V I} {B : Finset (V × V)}

def Pair (B : Finset (V × V)) (s y : V) := ∀ t, (s,t) ∈ B → y = t

def advance (T : Finset V) (s y : V) (l : List (V × V)) :=
  if y ∈ T then l else (s,y)::l

structure Board (T D Q : Finset V) (l : List (V × V)) : Prop where
  distinct : (l.map Prod.snd).Nodup
  heads : ∀ v, v ∈ l.map Prod.snd ↔ v ∈ D ∧ v ∉ Q
  sinks : ∀ v ∈ Q, v ∉ D ↔ v ∈ T
  outside : ∀ v ∈ D, v ∉ T

structure Paths (N : Network V I) (T : Finset V) (B : Finset (V × V))
    (D Q : Finset V) (l : List (V × V)) (g : V → V) : Prop where
  bij : Bij g D Q
  allowed : ∀ u ∈ D, N.direct u (g u)
  root : ∀ u ∈ D, ∃ p ∈ l, Route D g p.2 u
  pair : ∀ p ∈ l, ∀ t ∈ T, Route D g p.2 t → Pair B p.1 t

lemma Board.start (b : Board T D Q ((s,x)::l)) : x ∈ D ∧ x ∉ Q :=
  (b.heads x).mp (by simp)

lemma Board.rest (b : Board T D Q ((s,x)::l)) (p : V × V) (hp : p ∈ l) :
    p.2 ≠ x := by
  have hx := (List.nodup_cons.mp (show (x :: l.map Prod.snd).Nodup from b.distinct)).1
  intro e
  exact hx (List.mem_map.mpr ⟨p,hp,e⟩)

theorem Board.shrink (b : Board T D Q ((s,x)::l)) (hy : y ∈ Q) :
    Board T (D.erase x) (Q.erase y) (advance T s y l) := by
  obtain ⟨hx,hn⟩ := b.start
  have ne : y ≠ x := ne_of_mem_of_not_mem hy hn
  obtain ⟨hx',nd⟩ := List.nodup_cons.mp (show (x :: l.map Prod.snd).Nodup from b.distinct)
  have rest (v : V) : v ∈ l.map Prod.snd ↔ v ≠ x ∧ v ∈ D ∧ v ∉ Q := by
    have eq := b.heads v
    simp only [List.map_cons,List.mem_cons] at eq
    by_cases he : v = x
    · subst v
      simp [hx']
    simp only [he,false_or] at eq
    rw [eq]; tauto
  have sink := b.sinks y hy
  constructor
  · unfold advance
    split
    · exact nd
    simp only [List.map_cons,List.nodup_cons,nd,and_true]
    exact fun h => ((rest y).mp h).2.2 hy
  · intro v
    simp only [advance,mem_erase]
    by_cases hv : v = y
    · subst v
      split <;> simp only [List.map_cons,List.mem_cons,rest,hy] <;> tauto
    split <;> simp only [List.map_cons,List.mem_cons,rest,hv] <;> tauto
  · intro v hv
    have hq := (mem_erase.mp hv).2
    have nv := ne_of_mem_of_not_mem hq hn
    rw [← b.sinks _ hq,mem_erase]; tauto
  exact fun _ h => b.outside _ (mem_erase.mp h).2

lemma Bij_erase (a : Bij g D Q) (h : x ∈ D) :
    Bij g (D.erase x) (Q.erase (g x)) := by
  constructor
  · intro u hu
    obtain ⟨n,m⟩ := mem_erase.mp hu
    exact mem_erase.mpr ⟨fun e => n (a.inj _ m _ h e),a.into _ m⟩
  · exact fun u hu v hv => a.inj u (mem_erase.mp hu).2 v (mem_erase.mp hv).2
  intro v hv
  obtain ⟨n,m⟩ := mem_erase.mp hv
  obtain ⟨u,hu,rfl⟩ := a.onto _ m
  exact ⟨u,mem_erase.mpr ⟨mt (congrArg g) n,hu⟩,rfl⟩

lemma extend (hx : x ∈ D) (hy : y ∈ Q) (a : Bij f (D.erase x) (Q.erase y)) :
    ∃ g, Bij g D Q ∧ g x = y ∧ ∀ u ∈ D.erase x, g u = f u := by
  let g := fun u => if u = x then y else f u
  have eq : g x = y := ite_eq_left rfl
  have other (u : V) (h : u ∈ D.erase x) : g u = f u := ite_eq_right (mem_erase.mp h).1
  have into (u : V) (h : u ∈ D) : g u ∈ Q := by
    by_cases he : u = x
    · rwa [he,eq]
    have ht := mem_erase.mpr ⟨he,h⟩
    rw [other _ ht]
    exact (mem_erase.mp (a.into _ ht)).2
  have iff (u : V) (h : u ∈ D) : g u = y ↔ u = x := by
    by_cases he : u = x
    · simp only [he,eq]
    have ht := mem_erase.mpr ⟨he,h⟩
    rw [other _ ht]
    exact iff_of_false (mem_erase.mp (a.into _ ht)).1 he
  refine ⟨g,⟨into,?_,?_⟩,eq,other⟩
  · intro u hu v hv e
    have h : u = x ↔ v = x := by rw [← iff u hu,← iff v hv,e]
    by_cases n : u = x
    · exact n.trans (h.mp n).symm
    have p := mem_erase.mpr ⟨n,hu⟩
    have q := mem_erase.mpr ⟨mt h.mpr n,hv⟩
    rw [other _ p,other _ q] at e
    exact a.inj _ p _ q e
  intro v hv
  by_cases he : v = y
  · exact ⟨x,hx,eq.trans he.symm⟩
  obtain ⟨u,hu,e⟩ := a.onto _ (mem_erase.mpr ⟨he,hv⟩)
  exact ⟨u,(mem_erase.mp hu).2,(other _ hu).trans e⟩

lemma drop_route {a u : V} (h : Bij g D Q) (hx : x ∉ Q)
    (p : Route D g a u) (ha : a ≠ x) : u ≠ x ∧ Route (D.erase x) g a u := by
  induction p with
  | nil => exact ⟨ha,.nil⟩
  | step _ he ih =>
    exact ⟨ne_of_mem_of_not_mem (h.into _ he) hx,.step ih.2 (mem_erase.mpr ⟨ih.1,he⟩)⟩

lemma pop_route {u : V} (h : Bij g D Q) (hx : x ∉ Q) (p : Route D g x u) :
    u = x ∨ Route (D.erase x) g (g x) u ∧ u ≠ x := by
  induction p with
  | nil => exact .inl rfl
  | @step v _ hv ih =>
    refine .inr ⟨?_,ne_of_mem_of_not_mem (h.into v hv) hx⟩
    rcases ih with rfl|⟨q,n⟩
    · exact .nil
    exact .step q (mem_erase.mpr ⟨n,hv⟩)

lemma grow_route {a u : V} (p : Route (D.erase x) g a u) : Route D g a u := by
  induction p with
  | nil => exact .nil
  | step _ hv ih => exact .step ih (mem_erase.mp hv).2

end ATSPCore.Packing
