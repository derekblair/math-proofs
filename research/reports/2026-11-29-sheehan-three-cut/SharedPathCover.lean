import Std

namespace SharedPathCover

def edges : List (Nat × Nat) :=
  [(0,1),(1,2),(3,4),(4,5),(6,7),(7,8),(9,10),(10,11),(12,13),(13,14),
   (2,3),(3,8),(8,9),(5,6),(5,12),(11,12),(0,14)]

def incident (v : Nat) (e : Nat × Nat) : Bool := decide (e.1 = v ∨ e.2 = v)

def degree (f : Nat → Bool) (v : Nat) : Nat :=
  ((edges.zipIdx).filter (fun e => f e.2 && incident v e.1)).length

def terminal (v : Nat) : Bool := decide (v ∈ [0,2,6,9,11,14])
def boundary (f : Nat → Bool) (v : Nat) : Bool := decide (degree f v = 1)


def canonical (a b c : Bool) (i : Nat) : Bool :=
  if i < 10 then true else
  if i = 10 then !a else if i = 11 then a else if i = 12 then !a else
  if i = 13 then !b else if i = 14 then b else if i = 15 then !b else c

theorem degree_constraints (f : Nat → Bool)
    (hi : ∀ v : Fin 15, terminal v = false → degree f v = 2) :
    ∀ i : Fin 17, f i = canonical (f 11) (f 14) (f 16) i := by
  have h1 := hi ⟨1, by decide⟩ (by decide)
  have hh0 : f 0 = true ∧ f 1 = true := by
    cases hA : f 0 <;> cases hB : f 1 <;> simp [degree, edges, incident, hA, hB] at h1 ⊢
  obtain ⟨hF0, hF1⟩ := hh0
  have h4 := hi ⟨4, by decide⟩ (by decide)
  have hh2 : f 2 = true ∧ f 3 = true := by
    cases hA : f 2 <;> cases hB : f 3 <;> simp [degree, edges, incident, hA, hB] at h4 ⊢
  obtain ⟨hF2, hF3⟩ := hh2
  have h7 := hi ⟨7, by decide⟩ (by decide)
  have hh4 : f 4 = true ∧ f 5 = true := by
    cases hA : f 4 <;> cases hB : f 5 <;> simp [degree, edges, incident, hA, hB] at h7 ⊢
  obtain ⟨hF4, hF5⟩ := hh4
  have h10 := hi ⟨10, by decide⟩ (by decide)
  have hh6 : f 6 = true ∧ f 7 = true := by
    cases hA : f 6 <;> cases hB : f 7 <;> simp [degree, edges, incident, hA, hB] at h10 ⊢
  obtain ⟨hF6, hF7⟩ := hh6
  have h13 := hi ⟨13, by decide⟩ (by decide)
  have hh8 : f 8 = true ∧ f 9 = true := by
    cases hA : f 8 <;> cases hB : f 9 <;> simp [degree, edges, incident, hA, hB] at h13 ⊢
  obtain ⟨hF8, hF9⟩ := hh8
  have h3 := hi ⟨3, by decide⟩ (by decide)
  have hF10 : f 10 = !f 11 := by
    cases hA : f 10 <;> cases hB : f 11 <;> simp [degree, edges, incident, hF2, hA, hB] at h3 ⊢
  have h8 := hi ⟨8, by decide⟩ (by decide)
  have hF12 : f 12 = !f 11 := by
    cases hA : f 12 <;> cases hB : f 11 <;> simp [degree, edges, incident, hF5, hA, hB] at h8 ⊢
  have h5 := hi ⟨5, by decide⟩ (by decide)
  have hF13 : f 13 = !f 14 := by
    cases hA : f 13 <;> cases hB : f 14 <;> simp [degree, edges, incident, hF3, hA, hB] at h5 ⊢
  have h12 := hi ⟨12, by decide⟩ (by decide)
  have hF15 : f 15 = !f 14 := by
    cases hA : f 15 <;> cases hB : f 14 <;> simp [degree, edges, incident, hF8, hA, hB] at h12 ⊢
  intro i
  have he : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 := by omega
  rcases he with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he <;> simp [canonical, he, hF0, hF1, hF2, hF3, hF4, hF5, hF6, hF7, hF8, hF9, hF10, hF12, hF13, hF15]


def chosen (f : Nat → Bool) : List (Nat × Nat) :=
  ((edges.zipIdx).filter (fun e => f e.2)).map Prod.fst

def ends (f : Nat → Bool) : List Nat :=
  (List.range 15).filter (boundary f)

def splitTerminals (f : Nat → Bool) : Bool :=
  (ends f).contains 0 && (ends f).contains 14 && decide ((ends f).length = 4)

def mixedTerminals (f : Nat → Bool) : Bool :=
  (decide ((ends f).length = 2)) &&
  ((ends f).contains 0 || (ends f).contains 14) &&
  ((ends f).contains 2 || (ends f).contains 6 || (ends f).contains 9 || (ends f).contains 11)

def setA : List Nat := [3,4,5,6,7,8]

def cycleObstruction (f : Nat → Bool) : Bool :=
  (chosen f).all (fun e => decide ((e.1 ∈ setA) = (e.2 ∈ setA))) &&
  setA.all (fun v => decide (degree f v = 2))

def adj (f : Nat → Bool) (u v : Nat) : Bool :=
  (chosen f).contains (u,v) || (chosen f).contains (v,u)

def walk : (Nat → Bool) → List Nat → Bool
  | f, u::v::xs => adj f u v && walk f (v::xs)
  | _, _ => true

def pathObstruction (f : Nat → Bool) : Bool :=
  walk f [0,1,2,3,4,5,12,13,14]

theorem canonical_mixed (a b c : Bool) :
    mixedTerminals (canonical a b c) = false := by
  cases a <;> cases b <;> cases c <;> decide

theorem canonical_split (a b c : Bool) :
    splitTerminals (canonical a b c) = true →
    cycleObstruction (canonical a b c) = true ∨ pathObstruction (canonical a b c) = true := by
  cases a <;> cases b <;> cases c <;> decide


theorem index_bound (e : (Nat × Nat) × Nat) (he : e ∈ edges.zipIdx) : e.2 < 17 := by
  have h := (List.mem_zipIdx he).2.1
  simpa [edges] using h

theorem canonical_chosen (f : Nat → Bool)
    (h : ∀ i : Fin 17, f i = canonical (f 11) (f 14) (f 16) i) :
    chosen f = chosen (canonical (f 11) (f 14) (f 16)) := by
  unfold chosen
  congr 1
  apply List.filter_congr
  intro x hx
  exact h ⟨x.2, index_bound x hx⟩

theorem canonical_degree (f : Nat → Bool)
    (h : ∀ i : Fin 17, f i = canonical (f 11) (f 14) (f 16) i) :
    ∀ v, degree f v = degree (canonical (f 11) (f 14) (f 16)) v := by
  intro v
  unfold degree
  congr 1
  apply List.filter_congr
  intro x hx
  rw [h ⟨x.2, index_bound x hx⟩]

theorem counterexample (f : Nat → Bool)
    (hi : ∀ v : Fin 15, terminal v = false → degree f v = 2) :
    mixedTerminals f = false ∧
    (splitTerminals f = true → cycleObstruction f = true ∨ pathObstruction f = true) := by
  have h := degree_constraints f hi
  have hd := canonical_degree f h
  have hc := canonical_chosen f h
  have hb : boundary f = boundary (canonical (f 11) (f 14) (f 16)) := by
    funext v
    simp [boundary, hd v]
  have he : ends f = ends (canonical (f 11) (f 14) (f 16)) := by
    simp [ends, hb]
  have hcycle : cycleObstruction f = cycleObstruction (canonical (f 11) (f 14) (f 16)) := by
    simp [cycleObstruction, hc, hd]
  have ha : adj f = adj (canonical (f 11) (f 14) (f 16)) := by
    funext u v
    simp [adj, hc]
  have hp : pathObstruction f = pathObstruction (canonical (f 11) (f 14) (f 16)) := by
    simp [pathObstruction, walk, ha]
  constructor
  · simpa only [mixedTerminals, he] using canonical_mixed (f 11) (f 14) (f 16)
  · intro hs
    have hs' : splitTerminals (canonical (f 11) (f 14) (f 16)) = true := by
      simpa only [splitTerminals, he] using hs
    rw [hcycle, hp]
    exact canonical_split (f 11) (f 14) (f 16) hs'

def Q : List Nat := List.range 15
def R₁ : List Nat := [9,10,11]
def R₂ : List Nat := [6,7,8,3,4,5,12,13,14,0,1,2]

theorem planted :
    Q.Nodup ∧ Q.length = 15 ∧ walk (fun _ => true) Q = true ∧
    (R₁ ++ R₂).Nodup ∧ (R₁ ++ R₂).length = 15 ∧
    (∀ v : Fin 15, v.val ∈ R₁ ++ R₂) ∧
    walk (fun _ => true) R₁ = true ∧ walk (fun _ => true) R₂ = true := by decide

#print axioms counterexample
#print axioms planted
end SharedPathCover

