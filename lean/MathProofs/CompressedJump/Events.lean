import MathProofs.CompressedJump.Direct

/-! # What can end a maximal direct batch? -/
namespace CompressedJump.Scheduler.Bulk
open Batch
variable {α : Type*} {A T : List α} {f r : α → Int} {H : Int}
    {k N : Nat} {d : α}

/-- A member is down to one copy or a new competitor has joined. -/
def Boundary (A T : List α) (r f : α → Int) (H : Int) (k : Nat) :=
  (∃ a ∈ T, r a - k = 1) ∨ (∃ a ∈ A, a ∉ T ∧ f a = H-k)

theorem another (t : Top A f H T) (pos : ∀ a ∈ A, 0 < r a)
    (more : k+1 ≤ N) (le : k ≤ rounds N A r f H) (no : ¬ Boundary A T r f H k) :
    k+1 ≤ rounds N A r f H := by
  obtain ⟨_,stock,low⟩ := (rounds_iff t pos).mp le
  refine (rounds_iff t pos).mpr ⟨more,fun a ma => ?_,fun a ma out => ?_⟩
  · have := stock a ma
    have : r a - k ≠ 1 := fun eq => no (.inl ⟨a,ma,eq⟩)
    omega
  · have := low a ma out
    have : f a ≠ H-k := fun eq => no (.inr ⟨a,ma,out,eq⟩)
    omega

theorem room_left (t : Top A f H T) (ne : 0 < T.length) (pos : ∀ a ∈ A, 0 < r a)
    (bounded : ∀ a ∈ A, r a ≤ N) (le : k ≤ rounds N A r f H) : k+1 ≤ N := by
  obtain ⟨a,ma⟩ := List.exists_mem_of_ne_nil T (List.ne_nil_of_length_pos ne)
  have := ((rounds_iff t pos).mp le).2.1 a ma
  have := bounded _ (t.sub ma)
  omega

theorem tied_end (t : Top A f H T) (ne : 0 < T.length) (pos : ∀ a ∈ A, 0 < r a)
    (bounded : ∀ a ∈ A, r a ≤ N) (eq : k = rounds N A r f H) :
    Boundary A T r f H k := by
  by_contra no
  have := another t pos (room_left t ne pos bounded eq.le) eq.le no
  omega

theorem paired_end (t : Top A f H T) (ne : 0 < T.length) (pos : ∀ a ∈ A, 0 < r a)
    (bounded : ∀ a ∈ A, r a ≤ N) (stock : 0 < r d)
    (eq : k = pairedRounds N A r f H d T.length) :
    Boundary A T r f H k ∨ r d - k*(T.length : Int) ≤ T.length ∨
      (f d - k*(T.length : Int)) - (H-k) ≤ T.length := by
  obtain ⟨le,_,gap⟩ := (paired_iff t ne pos stock).mp eq.le
  by_contra! bad
  have next : k+1 ≤ pairedRounds N A r f H d T.length := by
    refine (paired_iff t ne pos stock).mpr
      ⟨another t pos (room_left t ne pos bounded le) le bad.1,?_,?_⟩
    · rw [Int.natCast_succ,Int.add_mul,Int.one_mul];omega
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | e
      · exact gap i lt
      · rw [e,Int.mul_sub,Int.mul_one];omega
  omega

variable [DecidableEq α]

/-- A genuine new tie adds a member at the updated top height. -/
theorem growth (t : Top A f H T) (m : ∃ a ∈ A, a ∉ T ∧ f a = H-k)
    (nd : A.Nodup) (low : ∀ a ∈ A, a ∉ T → f a ≤ H-k) :
    ∃ U, Top A (shift f T k) (H-k) U ∧ T ⊆ U ∧ T.length < U.length := by
  let U := A.filter (fun a => decide (shift f T k a = H-k))
  have top : Top A (shift f T k) (H-k) U := by
    refine ⟨nd.filter _,by simp [U],fun a ma => ?_⟩
    by_cases y : a ∈ T
    · simp [shift,t.nd.count_of_mem y,((t.mem _).mp y).2]
    · simpa [shift,List.count_eq_zero.mpr y] using low a ma y
  have sub : T ⊆ U := fun a ha => (top.mem a).mpr ⟨t.sub ha,
    by simp [shift,t.nd.count_of_mem ha,((t.mem _).mp ha).2]⟩
  obtain ⟨x,mx,out,e⟩ := m
  have xU := (top.mem x).mpr ⟨mx,by simp [shift,List.count_eq_zero.mpr out,e]⟩
  refine ⟨U,top,sub,?_⟩
  exact (List.nodup_cons.mpr ⟨out,t.nd⟩).length_le_of_subset
    (show x :: T ⊆ U from List.cons_subset.mpr ⟨xU,sub⟩)

end CompressedJump.Scheduler.Bulk
