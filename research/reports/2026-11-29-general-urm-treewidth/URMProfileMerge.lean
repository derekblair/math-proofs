import URMProfile

namespace URMSignedRank.Fiber
open Finset

/-- Keep every step of the merge. Record a free level exactly for
a step taking no pinned side. -/
def profile (p : Path) := p.map Option.isSome

theorem profile_spec (p : Path) :
    (pins (profile p)).length = (picture p).length ∧ free (profile p) = hidden p := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons m p ih =>
    change (pins (m.isSome :: profile p)).length = _ ∧ free (m.isSome :: profile p) = _
    cases m <;> simp [pins,free,picture,hidden,ih]

def matchingPaths (w : List Move) (ps : List Path) : Family :=
  (ps.filter fun p => decide (picture p = w)).map profile

theorem matching_spec (w : List Move) (ps : List Path) :
    Valid w.length (matchingPaths w ps) ∧
    totalSign (matchingPaths w ps) = weigh ps (hit w 1) := by
  constructor
  · intro l hl
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
    exact (profile_spec p).1.trans
      (congrArg List.length (of_decide_eq_true (List.mem_filter.mp hp).2))
  · induction ps with
    | nil => rfl
    | cons p ps ih =>
      have cons : weigh (p::ps) (hit w 1) =
          (-1 : ℤ)^hidden p * hit w 1 (picture p) + weigh ps (hit w 1) := by
        simp [weigh]
      rw [cons,← ih]
      by_cases h : picture p = w
      · have eq : matchingPaths w (p::ps) = profile p :: matchingPaths w ps := by
          simp [matchingPaths,h]
        rw [eq,total_cons]
        simp [sign,(profile_spec p).2,hit,h]
      · have eq : matchingPaths w (p::ps) = matchingPaths w ps := by
          simp [matchingPaths,h]
        rw [eq]
        simp [hit,h]

theorem merge_pair (L R : Finset ℕ) (l r : Profile)
    (hl : (pins l).length = L.card) (hr : (pins r).length = R.card) :
    Valid (L ∪ R).card (matchingPaths (pattern L R) (paths l r)) ∧
    totalSign (matchingPaths (pattern L R) (paths l r)) = sign l * sign r := by
  obtain ⟨fit,eq⟩ := matching_spec (pattern L R) (paths l r)
  rw [pattern_length] at fit
  obtain ⟨left,right⟩ := pattern_sides L R
  have a : pins l = lefts (pattern L R) := by rw [left,← hl,← pins_length]
  have b : pins r = rights (pattern L R) := by rw [right,← hr,← pins_length]
  exact ⟨fit,eq.trans ((fiber_hit l r _ 1 a b).trans (mul_one _))⟩

theorem valid_append {n : ℕ} {xs ys : Family} (l : Valid n xs) (r : Valid n ys) :
    Valid n (xs ++ ys) := by
  intro i hi
  exact (List.mem_append.mp hi).elim (l i) (r i)

theorem total_append (xs ys : Family) :
    totalSign (xs ++ ys) = totalSign xs + totalSign ys := by simp [totalSign]

theorem batch (i j : ℕ) (xs : Family) (fit : Valid i xs)
    (f : Profile → Family) (a : ℤ)
    (step : ∀ l, (pins l).length = i →
      Valid j (f l) ∧ totalSign (f l) = sign l * a) :
    Valid j (xs.flatMap f) ∧ totalSign (xs.flatMap f) = totalSign xs * a := by
  induction xs with
  | nil => simp [Valid,totalSign]
  | cons l xs ih =>
    obtain ⟨ok,eq⟩ := step l (fit l (by simp))
    obtain ⟨tail,massEq⟩ := ih (fun i hi => fit i (List.mem_cons_of_mem _ hi))
    rw [List.flatMap_cons,total_append,eq,massEq,total_cons,add_mul]
    exact ⟨valid_append ok tail,rfl⟩

/-- Cross the child lists before projecting to the positions that
survive the scan. Different paths can give identical profiles. -/
def mergeProfiles (L R : Finset ℕ) (xs ys : Family) : Family :=
  xs.flatMap fun l => ys.flatMap fun r => matchingPaths (pattern L R) (paths l r)

theorem merge_spec (L R : Finset ℕ) (xs ys : Family)
    (hl : Valid L.card xs) (hr : Valid R.card ys) :
    Valid (L ∪ R).card (mergeProfiles L R xs ys) ∧
    totalSign (mergeProfiles L R xs ys) = totalSign xs * totalSign ys := by
  unfold mergeProfiles
  apply batch _ _ _ hl
  intro l h
  rw [mul_comm (sign l)]
  apply batch _ _ _ hr
  intro r k
  rw [mul_comm (sign r)]
  exact merge_pair L R l r h k

end URMSignedRank.Fiber
#print axioms URMSignedRank.Fiber.profile_spec
#print axioms URMSignedRank.Fiber.matching_spec
#print axioms URMSignedRank.Fiber.merge_pair
#print axioms URMSignedRank.Fiber.valid_append
#print axioms URMSignedRank.Fiber.total_append
#print axioms URMSignedRank.Fiber.batch
#print axioms URMSignedRank.Fiber.merge_spec
