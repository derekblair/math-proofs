import MathProofs.DyadicRank.ElasticDirectory

/-! Tag each operation with its graph order. A lookup after any
mixed trace agrees with running just that order's subsequence. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic

structure Event where
  order : ℕ
  op : Op (pageWidth order)

def project (n : ℕ) : List Event → List (Op (pageWidth n))
  | [] => []
  | ⟨m,op⟩ :: xs =>
    if h : m = n then (h ▸ op) :: project n xs else project n xs

def dispatch (d : Directory) (e : Event) :=
  save d e.order (step (lookup e.order d) e.op)

def mixed (d : Directory) (xs : List Event) := xs.foldl dispatch d

theorem mixed_eq (d : Directory) (xs : List Event) (n : ℕ) :
    lookup n (mixed d xs) = run (lookup n d) (project n xs) := by
  induction xs generalizing d with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨m,op⟩ := e
    change lookup n (mixed (save d m (step (lookup m d) op)) xs) = _
    rw [ih,project]
    by_cases h : m = n
    · subst m
      simp only [dite_eq_left rfl,lookup_save,run,List.foldl_cons]
    · rw [dite_eq_right h,lookup_other d h]

theorem project_protect (n i : ℕ) (xs : List Event) (h : (⟨n,.drop i⟩ : Event) ∉ xs) :
    Op.drop i ∉ project n xs := by
  induction xs with
  | nil => simp [project]
  | cons e xs ih =>
    obtain ⟨m,op⟩ := e
    have ht := ih (fun he => h (List.mem_cons_of_mem _ he))
    rw [project]
    by_cases he : m = n
    · subst m
      rw [dite_eq_left rfl]
      intro hl
      rcases List.mem_cons.mp hl with ho | ho
      · exact h (List.mem_cons.mpr (Or.inl (congrArg (Event.mk n) ho)))
      · exact ht ho
    · rw [dite_eq_right he]
      exact ht

theorem mixed_size (xs : List Event) (n : ℕ) :
    let s := lookup n (mixed [] xs)
    s.Fits ∧ s.bits.size = peak (empty (pageWidth n)) (project n xs) * (pageBits n+1) := by
  rw [mixed_eq,lookup]
  refine ⟨(run_peak (empty_fits _) _).1,?_⟩
  have hw : pageWidth n+1 = pageBits n+1 := congrArg (· + 1) (pageWidth_eq n)
  exact (run_size (project n xs)).trans (congrArg (peak (empty _) (project n xs) * ·) hw)

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic
