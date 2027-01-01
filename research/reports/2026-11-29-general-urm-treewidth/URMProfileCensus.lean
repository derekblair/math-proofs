import URMProfileProgram
import URMRootReduction

namespace URMForestLift.Reduction.Summary.Bits.Program
open URMTreewidth URMChoice Finset URMSignedRank.Fiber
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ}
    {G : SimpleGraph V} {td : NiceTD V} {a : Input V}

/-- Per weight, count unsigned positions by the number of selected
edges and the total number of levels, including those forgotten. -/
def census (a : Input V) (t : ℕ) (td : NiceTD V) (w : ℤ) : List (ℕ × ℕ) :=
  (Bundle.expand (instructions a t td)).flatMap fun p =>
    if p.weight = w then p.levels.map fun l => (p.degree,l.length) else []

def reference (td : NiceTD V) (G : SimpleGraph V) (a : Input V) (w : ℤ) : List (ℕ × ℕ) :=
  (candidatesAt G a w).toList.flatMap fun M =>
    (Graph.cells td M).toList.map fun ν => (M.card,ν.numLevels.val)

def term (dg : ℕ × ℕ) : Poly := (-1 : Poly)^dg.2 * (-Polynomial.X)^dg.1

/-- A single remaining *unsigned* obligation. A permutation is needed
because equal pairs can have many distinct occurrences on both sides. -/
def SameCensus (a : Input V) (t : ℕ) (td : NiceTD V) (G : SimpleGraph V) :=
  ∀ w, (census a t td w).Perm (reference td G a w)

theorem sum_groups {A B : Type} (xs : List A) (f : A → List B) (g : B → Poly) :
    ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.map_append,List.sum_append,ih,
      List.map_cons,List.sum_cons]

theorem sum_list {A : Type} (s : Finset A) (f : A → Poly) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  classical
  have aux (l : List A) (h : l.Nodup) :
      (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
    induction l with
    | nil => simp
    | cons x l ih =>
      obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h
      simp [fresh,ih nd]
  simpa using aux s.toList s.nodup_toList

theorem reference_sum (td : NiceTD V) (G : SimpleGraph V) (a : Input V) (w : ℤ) :
    ((reference td G a w).map term).sum = polynomialAt td G a w := by
  rw [reference,sum_groups,sum_list,polynomialAt]
  refine sum_congr rfl fun M _ => ?_
  rw [List.map_map,sum_list] <;> rfl

theorem no_pins_sum (xs : Family) (d : ℕ) (fit : Valid 0 xs) :
    ((xs.map fun l => (d,l.length)).map term).sum =
      (totalSign xs : Poly) * (-Polynomial.X)^d := by
  induction xs with
  | nil => simp [totalSign]
  | cons l xs ih =>
    have len := free_pins l
    rw [fit l (by simp),add_zero] at len
    have tail := ih (fun i hi => fit i (List.mem_cons_of_mem _ hi))
    rw [List.map_cons,List.map_cons,List.sum_cons,tail,total_cons,Int.cast_add,add_mul]
    simp only [term,URMSignedRank.Fiber.sign,len,Int.cast_pow,Int.cast_neg,Int.cast_one]

theorem root_profiles (h : td.RootValid G t) (a : Input V)
    (p : Bundle (t+1)) (hp : p ∈ Bundle.expand (instructions a t td)) :
    p.Sound ∧ Valid 0 p.levels := by
  have runs := Bundle.expansion (Polynomial.X : Poly) (instructions a t td)
  have ok := runs.1 p hp
  have mem : Bundle.read (Polynomial.X : Poly) p ∈ expanded a t td := by
    rw [expanded,← runs.2]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  have eq : p.state = key (initial (t+1)) :=
    (history_activity a Polynomial.X h.1 (fun _ => 0) _ mem).2 h.2.1
  have fit := ok.1
  rw [eq] at fit
  change Valid (pinCount (canonical (initial (t+1)))) p.levels at fit
  rw [initial_count] at fit
  exact ⟨ok,fit⟩

/-- Unconditional on a valid tree. Every sign is now taken once from
the total length of a profile, without using any local sign. -/
theorem census_sum (h : td.RootValid G t) (a : Input V) (w : ℤ) :
    ((expanded a t td).map fun p => atWeight p.2 w).sum =
      ((census a t td w).map term).sum := by
  rw [expanded,← (Bundle.expansion (Polynomial.X : Poly) (instructions a t td)).2,
    List.map_map,census,sum_groups]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  by_cases hit : p.weight = w
  · simp only [Function.comp_apply,atWeight,ite_eq_left hit]
    rw [ite_eq_left (show (Bundle.read (Polynomial.X : Poly) p).2.1 = w from hit)]
    exact (no_pins_sum _ _ (root_profiles h a p hp).2).symm
  · simp [Bundle.read,atWeight,hit]

theorem balanced_of_census (h : td.RootValid G t) (same : SameCensus a t td G) :
    Balanced a t td G := by
  intro w
  rw [census_sum h,← reference_sum]
  exact ((same w).map term).sum_eq

end
end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.sum_groups
#print axioms URMForestLift.Reduction.Summary.Bits.Program.sum_list
#print axioms URMForestLift.Reduction.Summary.Bits.Program.reference_sum
#print axioms URMForestLift.Reduction.Summary.Bits.Program.no_pins_sum
#print axioms URMForestLift.Reduction.Summary.Bits.Program.root_profiles
#print axioms URMForestLift.Reduction.Summary.Bits.Program.census_sum
#print axioms URMForestLift.Reduction.Summary.Bits.Program.balanced_of_census
