import MathProofs.HasseJump.BagDetourSearchSpec

/-! # Shortest residual paths by a finite table

Layer j stores one shortest route to the terminal from every vertex
that can reach it using at most j internal positions. Each update
uses the whole preceding layer. Deletions forbid internal positions.
Routes may repeat vertices, but a shortest one never needs to.
-/

namespace HasseJump.Frontier.Detour

variable {n : ℕ}

/-- The list omits both endpoints. The direct edge has empty interior. -/
inductive Route (G : Fin n → Fin n → Bool) (t : Fin n) : Fin n → List (Fin n) → Prop
  | edge {v} : G v t = true → Route G t v []
  | step {v x xs} : G v x = true → Route G t x xs → Route G t v (x :: xs)

def paths (G : Fin n → Fin n → Bool) (s t : Fin n) (P : Area n) : Prop :=
  ∃ l, Route G t s l ∧ s ∉ l ∧ t ∉ l ∧ l.Nodup ∧ l.toFinset = P

def Clear (X : Area n) (l : List (Fin n)) : Prop := ∀ x ∈ l, x ∉ X

def Optimal (G : Fin n → Fin n → Bool) (t : Fin n) (X : Area n)
    (v : Fin n) (l : List (Fin n)) : Prop :=
  ∀ u, Route G t v u → Clear X u → l.length ≤ u.length

variable {G : Fin n → Fin n → Bool} {s t v x : Fin n} {X : Area n}
  {l : List (Fin n)} {k : ℕ}

private theorem suffixRoute (r : Route G t v l) (free : Clear X l) (mem : x ∈ l) :
    ∃ u, Route G t x u ∧ Clear X u ∧ u.length < l.length := by
  induction r with
  | edge => exact (List.not_mem_nil mem).elim
  | @step v y ys _ rest ih =>
    have tail : Clear X ys := (List.forall_mem_cons.mp free).2
    rcases List.mem_cons.mp mem with eq | m
    · subst x
      exact ⟨ys,rest,tail,Nat.lt_succ_self _⟩
    obtain ⟨u,a,b,c⟩ := ih tail m
    exact ⟨u,a,b,c.trans (Nat.lt_succ_self _)⟩

theorem Optimal.no_start (best : Optimal G t X v l) (r : Route G t v l)
    (free : Clear X l) : v ∉ l := by
  intro mem
  obtain ⟨u,a,b,c⟩ := suffixRoute r free mem
  exact c.not_ge (best u a b)

theorem Optimal.simple (best : Optimal G t X v l) (r : Route G t v l)
    (free : Clear X l) : v ∉ l ∧ t ∉ l ∧ l.Nodup := by
  induction r with
  | edge => simp
  | @step v y ys edge rest ih =>
    obtain ⟨clearY,tail⟩ := List.forall_mem_cons.mp free
    have sub : Optimal G t X y ys := by
      intro u route ok
      exact Nat.le_of_succ_le_succ
        (best (y :: u) (.step edge route) (List.forall_mem_cons.mpr ⟨clearY,ok⟩))
    obtain ⟨absent,away,nd⟩ := ih sub tail
    have ne : t ≠ y := by
      intro eq
      have bad := best [] (.edge (by rw [eq]; exact edge)) (by simp [Clear])
      simp at bad
    exact ⟨best.no_start (.step edge rest) free,
      fun m => (List.mem_cons.mp m).elim ne away,List.nodup_cons.mpr ⟨absent,nd⟩⟩

abbrev Table (n : ℕ) := List (Option (List (Fin n)))

def fetch (row : Table n) (v : Fin n) := row.getD v.val none

def successors (G : Fin n → Fin n → Bool) (X : Area n) (row : Table n)
    (v : Fin n) : List (List (Fin n)) :=
  (List.finRange n).filterMap fun y =>
    if G v y = true ∧ y ∉ X then (fetch row y).map (List.cons y) else none

def advance (G : Fin n → Fin n → Bool) (X : Area n) (row : Table n)
    (v : Fin n) : Option (List (Fin n)) :=
  match fetch row v with
  | some l => some l
  | none => (successors G X row v).head?

def layers (G : Fin n → Fin n → Bool) (t : Fin n) (X : Area n) : ℕ → Table n
  | 0 => (List.finRange n).map fun v => if G v t then some [] else none
  | j+1 => (List.finRange n).map (advance G X (layers G t X j))

theorem mem_successors {row : Table n} :
    l ∈ successors G X row v ↔
      ∃ y ys, G v y = true ∧ y ∉ X ∧ fetch row y = some ys ∧ y :: ys = l := by
  rw [successors,List.mem_filterMap]
  constructor
  · rintro ⟨y,_,eq⟩
    split at eq
    · rename_i hit
      obtain ⟨ys,h,rfl⟩ := Option.map_eq_some_iff.mp eq
      exact ⟨y,ys,hit.1,hit.2,h,rfl⟩
    cases eq
  rintro ⟨y,ys,e,ok,h,rfl⟩
  refine ⟨y,List.mem_finRange _,?_⟩
  have take : G v y = true ∧ y ∉ X := ⟨e,ok⟩
  rw [if_pos take,h,Option.map_some]

private theorem fetch_map (f : Fin n → Option (List (Fin n))) (v : Fin n) :
    fetch ((List.finRange n).map f) v = f v := by
  have hv : v.val < ((List.finRange n).map f).length := by
    rw [List.length_map,List.length_finRange]
    exact v.isLt
  rw [fetch,List.getD_eq_getElem _ _ hv,List.getElem_map,List.getElem_finRange]
  rfl

theorem seen (r : Route G t v l) (free : Clear X l) (size : l.length ≤ k) :
    fetch (layers G t X k) v ≠ none := by
  induction k generalizing v l with
  | zero =>
    have eq : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    cases r with
    | edge e => simp [layers,fetch_map,e]
  | succ k ih =>
    rw [layers,fetch_map,advance]
    cases prev : fetch (layers G t X k) v with
    | some u => exact fun e => by cases e
    | none =>
      change (successors G X (layers G t X k) v).head? ≠ none
      intro no
      have empty := List.head?_eq_none_iff.mp no
      cases r with
      | edge e => exact ih (.edge e) free (Nat.zero_le _) prev
      | @step v y ys e tail =>
        obtain ⟨hy,ok⟩ := List.forall_mem_cons.mp free
        have found := ih tail ok (Nat.le_of_succ_le_succ size)
        cases eq : fetch (layers G t X k) y with
        | none => exact found eq
        | some u =>
          have hit : y :: u ∈ successors G X (layers G t X k) v :=
            mem_successors.mpr ⟨y,u,e,hy,eq,rfl⟩
          rw [empty] at hit
          exact List.not_mem_nil hit

theorem shortest (eq : fetch (layers G t X k) v = some l) :
    Route G t v l ∧ Clear X l ∧ l.length ≤ k ∧ Optimal G t X v l := by
  induction k generalizing v l with
  | zero =>
    rw [layers,fetch_map] at eq
    split at eq
    · rename_i e
      have nil : [] = l := Option.some.inj eq
      subst l
      exact ⟨.edge e,by simp [Clear],le_rfl,fun _ _ _ => Nat.zero_le _⟩
    cases eq
  | succ k ih =>
    rw [layers,fetch_map,advance] at eq
    cases prev : fetch (layers G t X k) v with
    | some u =>
      rw [prev] at eq
      have same : u = l := Option.some.inj eq
      subst u
      obtain ⟨route,free,small,best⟩ := ih prev
      exact ⟨route,free,Nat.le_succ_of_le small,best⟩
    | none =>
      rw [prev] at eq
      change (successors G X (layers G t X k) v).head? = some l at eq
      obtain ⟨y,ys,e,hy,h,rfl⟩ := mem_successors.mp (List.mem_of_head? eq)
      obtain ⟨route,free,small,_⟩ := ih h
      refine ⟨.step e route,List.forall_mem_cons.mpr ⟨hy,free⟩,Nat.succ_le_succ small,?_⟩
      intro u p good
      have large : ¬ u.length ≤ k := fun le => seen p good le prev
      rw [List.length_cons]
      omega

/-- Simplify an arbitrary walk without introducing any new vertex.
The endpoints themselves may have occurred in the original interior. -/
theorem Route.trim (r : Route G t s l) :
    ∃ P, paths G s t P ∧ P.card ≤ l.length ∧ P ⊆ l.toFinset := by
  let X : Area n := Finset.univ \ l.toFinset
  have ok : Clear X l :=
    fun _ hx h => (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr hx)
  have present := seen r ok le_rfl
  cases e : fetch (layers G t X l.length) s with
  | none => exact (present e).elim
  | some u =>
    obtain ⟨route,free,small,best⟩ := shortest e
    obtain ⟨a,b,nd⟩ := best.simple route free
    refine ⟨u.toFinset,⟨u,route,a,b,nd,rfl⟩,(List.toFinset_card_le u).trans small,?_⟩
    intro y hy
    by_contra out
    exact free y (List.mem_toFinset.mp hy)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,out⟩)

end HasseJump.Frontier.Detour
