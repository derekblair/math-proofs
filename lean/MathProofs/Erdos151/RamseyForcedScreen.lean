import MathProofs.Erdos151.RamseyForceRows

/-! A maximal row meeting every independent six need not survive.
Once this row is chosen, two further rows cannot both miss any
independent five missed by the chosen row. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.CutSearch

def extraTestsAt (k : ℕ) (g : List ℕ) (r : ℕ) :=
  ((allRows g).filter fun z => decide (z.2 = k+1 ∨ (z.2 = k ∧ z.1 &&& r = 0))).map
    fun z => (z.1,6)

def extraCheckFor (partners k : ℕ) (g : List ℕ) (r : ℕ) :=
  let tests := extraTestsAt k g r
  let tags := (rows g).map fun z => signature z.1 tests
  (tags.all fun a => a != 0) && excludes partners tags

abbrev extraCheckAt := extraCheckFor 6

abbrev extraTests := extraTestsAt 5
abbrev extraCheck := extraCheckAt 5

variable {g xs ys : List ℕ} {r d t : ℕ} {pool : List Pick}

private theorem pool_rows (m : xs ∈ within d t pool) :
    xs.length = d ∧ ∀ a ∈ xs, ∃ p ∈ pool, p.bits = a := by
  induction d generalizing xs t pool with
  | zero =>
    simp only [within,List.mem_singleton] at m
    simp [m]
  | succ d ih =>
    rw [within,List.mem_flatMap] at m
    obtain ⟨x,i,u⟩ := m
    split at u
    · obtain ⟨zs,v,rfl⟩ := List.mem_map.mp u
      obtain ⟨n,sub⟩ := ih v
      refine ⟨by rw [List.length_cons,n],?_⟩
      intro a j
      rcases List.mem_cons.mp j with e|k
      · exact ⟨x,i,e.symm⟩
      obtain ⟨p,l,e⟩ := sub a k
      exact ⟨p,(List.mem_filter.mp l).1,e⟩
    exact (List.not_mem_nil u).elim

private theorem extra_apart {tests : List (ℕ × ℕ)}
    (one : ∀ z ∈ tests, (ys.filter fun a => z.1 &&& a == 0).length ≤ 1) :
    (ys.map fun a => signature a tests).Pairwise (fun a b => a &&& b = 0) := by
  induction ys with
  | nil => exact List.Pairwise.nil
  | cons a ys ih =>
    rw [List.map_cons,List.pairwise_cons]
    constructor
    · intro b j
      obtain ⟨c,k,rfl⟩ := List.mem_map.mp j
      by_contra ne
      obtain ⟨i,hit⟩ := Nat.exists_testBit_of_ne_zero ne
      rw [Nat.testBit_and,Bool.and_eq_true] at hit
      obtain ⟨z,m,_,u,v⟩ := common_bit hit.1 hit.2
      have bound := one z m
      have present : c ∈ ys.filter (fun x => z.1 &&& x == 0) :=
        List.mem_filter.mpr ⟨k,by simp [v]⟩
      have pos := List.length_pos_iff.mpr (List.ne_nil_of_mem present)
      have keep : (z.1 &&& a == 0) = true := by simp [u]
      rw [List.filter_cons,ite_eq_left keep,List.length_cons] at bound
      omega
    apply ih
    intro z m
    have bound := one z m
    rw [List.filter_cons] at bound
    split at bound
    · rw [List.length_cons] at bound
      omega
    omega

private theorem disjoint_rows {tags : List ℕ} {n : ℕ} (safe : excludes n tags = true)
    (nz : (tags.all fun a => a != 0) = true) (size : ys.length = n)
    (mem : ∀ y ∈ ys, y ∈ tags) (apart : ys.Pairwise (fun a b => a &&& b = 0)) : False := by
  have both : ys.Nodup ∧ ∀ a ∈ ys, ∀ b ∈ ys, a ≠ b → a &&& b = 0 := by
    clear size
    induction ys with
    | nil => simp
    | cons x ys ih =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp apart
      obtain ⟨nd,pairs⟩ := ih (fun y i => mem y (List.mem_cons_of_mem _ i)) tail
      refine ⟨List.nodup_cons.mpr ⟨?_,nd⟩,?_⟩
      · intro i
        have zero := head x i
        rw [Nat.and_self] at zero
        have : x ≠ 0 := by simpa using List.all_eq_true.mp nz x (mem x (List.mem_cons_self ..))
        exact this zero
      intro a i b j ne
      rcases List.mem_cons.mp i with rfl|u
      · exact head b ((List.mem_cons.mp j).resolve_left ne.symm)
      rcases List.mem_cons.mp j with rfl|v
      · rw [Nat.and_comm]
        exact head a u
      exact pairs a u b v ne
  apply excludes_sound (D := ys.toFinset) safe ((List.toFinset_card_of_nodup both.1).trans size)
  · exact fun a i => mem a (List.mem_toFinset.mp i)
  exact fun a i b j => both.2 a (List.mem_toFinset.mp i) b (List.mem_toFinset.mp j)

theorem extra_absent_for {cap : ℕ} (check : extraCheckFor d cap g r = true)
    (m : xs ∈ survivors g (cap+1) (d+1) t true) :
    r ∉ xs := by
  intro chosen
  obtain ⟨left,right,rfl⟩ := List.append_of_mem chosen
  unfold survivors at m
  obtain ⟨poolMem,pass⟩ := List.mem_filter.mp m
  unfold respects passes at pass
  obtain ⟨length,present⟩ := pool_rows poolMem
  let rest := left ++ right
  have num : rest.length = d := by
    simp only [List.length_append,List.length_cons] at length
    unfold rest
    rw [List.length_append]
    omega
  have one (z) (i : z ∈ extraTestsAt cap g r) :
      (rest.filter fun a => z.1 &&& a == 0).length ≤ 1 := by
    unfold extraTestsAt at i
    obtain ⟨w,u,rfl⟩ := List.mem_map.mp i
    change (rest.filter fun a => w.1 &&& a == 0).length ≤ 1
    obtain ⟨j,k⟩ := List.mem_filter.mp u
    have bound := of_decide_eq_true (List.all_eq_true.mp pass w j)
    simp only [rest,List.filter_append,List.length_append] at bound ⊢
    rcases of_decide_eq_true k with sz|⟨sz,miss⟩
    · rw [List.filter_cons] at bound
      split at bound
      · rw [List.length_cons] at bound
        omega
      omega
    have keep : (w.1 &&& r == 0) = true := by simp [miss]
    rw [List.filter_cons,ite_eq_left keep,List.length_cons] at bound
    omega
  unfold extraCheckFor at check
  obtain ⟨nz,safe⟩ := Bool.and_eq_true_iff.mp check
  refine disjoint_rows (ys := rest.map fun a => signature a (extraTestsAt cap g r))
    safe nz (by rw [List.length_map,num]) ?_ (extra_apart one)
  intro a i
  obtain ⟨b,j,rfl⟩ := List.mem_map.mp i
  have full : b ∈ left ++ r :: right := by
    rcases List.mem_append.mp j with h|h
    · exact List.mem_append.mpr (.inl h)
    exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ h))
  obtain ⟨p,u,e⟩ := present b full
  obtain ⟨w,i,rfl⟩ := List.mem_map.mp u
  rw [← e]
  exact List.mem_map.mpr ⟨w,i,rfl⟩

theorem extra_absent_at {cap : ℕ} (check : extraCheckAt cap g r = true)
    (m : xs ∈ survivors g (cap+1) 7 t true) : r ∉ xs :=
  extra_absent_for (d := 6) check m

theorem extra_absent (check : extraCheck g r = true) (m : xs ∈ survivors g 6 7 38 true) :
    r ∉ xs := extra_absent_at (cap := 5) check m

end Erdos151.ActiveCuts.RowMasks.CutSearch
