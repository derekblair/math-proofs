import MathProofs.HasseJump.BagProfileBlockCell
import MathProofs.HasseJump.BagProfileBlockJoin

/-! # Tabulating the three-dimensional reconstruction grid

Use all triples of suffixes as keys. After n sweeps, all entries
whose remaining lengths sum to less than n are correct. Each sweep
reads a single previous table. List lookup suffices.
-/

namespace HasseJump.Frontier.Profile.Block

variable {α β : Type}

def suffixes : List α → List (List α)
  | [] => [[]]
  | x :: xs => (x :: xs) :: suffixes xs

theorem suffixes_length (xs : List α) : (suffixes xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [suffixes,List.length_cons,ih,List.length_cons]

theorem suffixes_self (xs : List α) : xs ∈ suffixes xs := by
  cases xs <;> rw [suffixes] <;> exact List.mem_cons_self

theorem suffixes_tail {x : α} {xs X : List α}
    (h : x :: xs ∈ suffixes X) : xs ∈ suffixes X := by
  induction X with
  | nil => simp [suffixes] at h
  | cons a as ih =>
    rw [suffixes,List.mem_cons] at h ⊢
    rcases h with eq | m
    · have e := (List.cons.inj eq).2
      rw [e]
      exact Or.inr (suffixes_self _)
    exact Or.inr (ih m)

abbrev Key (α β : Type) := List α × List β × List ℕ
abbrev Table (α β : Type) := List (Key α β × Option (List (α × β)))

def keys (X : List α) (Y : List β) (S : List ℕ) :=
  (suffixes X).product ((suffixes Y).product (suffixes S))

theorem keys_length (X : List α) (Y : List β) (S : List ℕ) :
    (keys X Y S).length = (X.length + 1) * ((Y.length + 1) * (S.length + 1)) := by
  simp only [keys,List.length_product,suffixes_length]

variable [DecidableEq α] [DecidableEq β]

def seek (k : Key α β) : Table α β → Option (List (α × β))
  | [] => none
  | (j,a) :: t => if k = j then a else seek k t

private theorem seek_map {k : Key α β} {ks : List (Key α β)} (mem : k ∈ ks)
    (f : Key α β → Option (List (α × β))) :
    seek k (ks.map fun j => (j,f j)) = f k := by
  induction ks with
  | nil => exact (List.not_mem_nil mem).elim
  | cons j js ih =>
    rw [List.map_cons,seek]
    by_cases e : k = j
    · rw [if_pos e,e]
    rw [if_neg e]
    exact ih ((List.mem_cons.mp mem).resolve_left e)

def read (t : Table α β) : Reader α β := fun xs ys s => seek (xs,ys,s) t

def sweep (f : α → ℕ) (g : β → ℕ) (ks : List (Key α β)) (t : Table α β) : Table α β :=
  ks.map fun p => (p,cell f g (read t) p.1 p.2.1 p.2.2)

def tabulate (f : α → ℕ) (g : β → ℕ) (ks : List (Key α β)) : ℕ → Table α β
  | 0 => []
  | n+1 => sweep f g ks (tabulate f g ks n)

variable {X xs : List α} {Y ys : List β} {S s : List ℕ} {n : ℕ}

theorem sweep_read (f : α → ℕ) (g : β → ℕ) (t : Table α β)
    (a : xs ∈ suffixes X) (b : ys ∈ suffixes Y) (c : s ∈ suffixes S) :
    read (sweep f g (keys X Y S) t) xs ys s = cell f g (read t) xs ys s := by
  have mem : (xs,ys,s) ∈ keys X Y S :=
    List.mem_product.mpr ⟨a,List.mem_product.mpr ⟨b,c⟩⟩
  exact seek_map mem (fun p => cell f g (read t) p.1 p.2.1 p.2.2)

theorem tabulate_spec (f : α → ℕ) (g : β → ℕ)
    (a : xs ∈ suffixes X) (b : ys ∈ suffixes Y) (c : s ∈ suffixes S)
    (fuel : xs.length + ys.length + s.length < n) :
    Spec f g xs ys s (read (tabulate f g (keys X Y S) n) xs ys s) := by
  induction n generalizing xs ys s with
  | zero => omega
  | succ n ih =>
    rw [tabulate,sweep_read f g _ a b c]
    cases xs <;> cases ys <;> cases s
    · rw [cell]
      refine ⟨?_,fun _ => ⟨[],rfl⟩⟩
      intro ps eq
      obtain rfl := Option.some.inj eq
      exact ⟨⟨.nil,.nil,le_rfl⟩,.nil,.nil⟩
    case cons.cons.cons x xs y ys z zs =>
      have a' := suffixes_tail a
      have b' := suffixes_tail b
      have c' := suffixes_tail c
      simp only [List.length_cons] at fuel
      apply cell_cons
      · exact ih a' b' c' (by omega)
      · exact ih a' b' c (by simp only [List.length_cons]; omega)
      · exact ih a' b c' (by simp only [List.length_cons]; omega)
      · exact ih a' b c (by simp only [List.length_cons]; omega)
      · exact ih a b' c' (by simp only [List.length_cons]; omega)
      · exact ih a b' c (by simp only [List.length_cons]; omega)
      · exact ih a b c' (by simp only [List.length_cons]; omega)
    all_goals
      rw [cell]
      refine ⟨fun _ e => by cases e,?_⟩
      rintro ⟨t,p,h⟩
      simp only [List.map_cons,List.map_nil] at p
      cases p <;> cases h

def solve (f : α → ℕ) (g : β → ℕ) (xs : List α) (ys : List β) (s : List ℕ) :=
  read (tabulate f g (keys xs ys s) (xs.length + ys.length + s.length + 1)) xs ys s

theorem solve_spec (f : α → ℕ) (g : β → ℕ) (xs : List α) (ys : List β) (s : List ℕ) :
    Spec f g xs ys s (solve f g xs ys s) :=
  tabulate_spec f g (suffixes_self xs) (suffixes_self ys) (suffixes_self s) (by omega)

theorem solve_iff (f : α → ℕ) (g : β → ℕ) (xs : List α) (ys : List β) (s : List ℕ) :
    (∃ ps, solve f g xs ys s = some ps) ↔ Fits (xs.map f) (ys.map g) s := by
  have h := solve_spec f g xs ys s
  refine ⟨?_,h.complete⟩
  rintro ⟨ps,e⟩
  have v := h.sound ps e
  exact ⟨_,v.walk,v.below⟩

variable {V : Type} [DecidableEq V]

/-- Reconstruct using the *reduced* output word. Even if the table
forgot the original sum path, the solver still finds real bags. -/
theorem reconstruct {M : Finset V} {u v : List (Finset V)} {a b : List ℕ} {k : ℕ}
    (both : Shared M u v) (cx : Connected u) (cy : Connected v)
    (hx : Below (u.map (load M)) a) (hy : Below (v.map (load M)) b)
    (hit : s ∈ sums k a b) :
    ∃ ps, solve (load M) (load M) u v (reduce s) = some ps ∧
      Witness M k (bags ps) (reduce s) ∧ Contains u (bags ps) ∧ Contains v (bags ps) ∧
      (bags ps).length ≤ u.length + v.length := by
  have spec := solve_spec (load M) (load M) u v (reduce s)
  obtain ⟨p,bound⟩ := mem_sums.mp hit
  obtain ⟨t,q,r⟩ := SumPath.replaceBoth hx hy p
  obtain ⟨ps,eq⟩ := spec.complete ⟨t,q,r.trans (reduce_spec s).1.1⟩
  have h := spec.sound ps eq
  have g := h.grid
  have le := h.below
  rw [← g.loads_eq both] at le
  refine ⟨ps,eq,⟨g.connected both cx cy,g.mask both,?_,le⟩,
    g.contains.1,g.contains.2,?_⟩
  · intro z hz
    have cap := le.cap ((reduce_spec s).1.2.cap bound)
    have size := cap (load M z) (List.mem_map.mpr ⟨z,hz,rfl⟩)
    unfold load at size
    omega
  rw [bags,List.length_map]
  exact g.bound

end HasseJump.Frontier.Profile.Block
