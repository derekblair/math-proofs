import MathProofs.ATSPCore.Guesses

/-! Stream exponential sets into a minimum. The consumer receives
one completed candidate. Duplicate visits are harmless for minima. -/
noncomputable section
namespace ATSPCore.Stream
open Finset Word
open scoped Classical
variable {α β : Type}

theorem ext_cost {a b : Option ℤ} (h : ∀ c, Le a c ↔ Le b c) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y => exact ((h y).mpr ⟨y,rfl,le_rfl⟩).elim (fun _ p => by cases p.1)
  | some x =>
    obtain ⟨y,rfl,le⟩ := (h x).mp ⟨x,rfl,le_rfl⟩
    obtain ⟨z,e,le'⟩ := (h y).mpr ⟨y,rfl,le_rfl⟩
    exact congrArg some (le_antisymm ((Option.some.inj e).trans_le le') le)

/-- Depth-first subset choice. Stop as soon as the remaining demand
is zero or exceeds the remaining supply. -/
def choose : List α → ℕ → (Finset α → Option ℤ) → Option ℤ
  | _, 0, f => f ∅
  | [], _+1, _ => none
  | x::l, k+1, f =>
    if k ≤ l.length then
      better (choose l (k+1) f) (choose l k (fun A => f (insert x A)))
    else none

lemma choose_spec {l : List α} (nd : l.Nodup) (k : ℕ) (f : Finset α → Option ℤ) (c : ℤ) :
    Le (choose l k f) c ↔ ∃ A ⊆ l.toFinset, A.card = k ∧ Le (f A) c := by
  induction l generalizing k f with
  | nil =>
    cases k with
    | zero => simp [choose]
    | succ => simp [choose,Le]
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp nd
    cases k with
    | zero => simp [choose]
    | succ k =>
      rw [choose,List.toFinset_cons]
      split
      next valid =>
        rw [le_better,ih hl,ih hl]
        constructor
        · rintro (⟨A,h,s,p⟩|⟨A,h,s,p⟩)
          · exact ⟨A,h.trans (subset_insert ..),s,p⟩
          have hn : x ∉ A := fun e => hx (List.mem_toFinset.mp (h e))
          exact ⟨insert x A,insert_subset_insert x h,by rw [card_insert_of_notMem hn,s],p⟩
        rintro ⟨A,h,s,p⟩
        by_cases a : x ∈ A
        · right
          refine ⟨A.erase x,?_,?_,by rwa [insert_erase a]⟩
          · intro v hv
            obtain ⟨n,e⟩ := mem_erase.mp hv
            exact (mem_insert.mp (h e)).resolve_left n
          have := card_erase_add_one a
          omega
        left
        exact ⟨A,fun v hv => (mem_insert.mp (h hv)).resolve_left
          (ne_of_mem_of_not_mem hv a),s,p⟩
      next invalid =>
        refine iff_of_false (by simp [Le]) ?_
        rintro ⟨A,h,s,_⟩
        have le := (card_le_card h).trans (card_insert_le ..)
        rw [List.toFinset_card_of_nodup hl] at le
        omega

theorem choose_eq (S : Finset α) (k : ℕ) (f : Finset α → Option ℤ) :
    choose S.toList k f = best (S.powersetCard k) f := by
  apply ext_cost
  intro c
  rw [choose_spec (nodup_toList _),toList_toFinset,le_best]
  simp only [mem_powersetCard,and_assoc]

/-- Count every recursive call, including immediately pruned branches. -/
def nodes : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _+1 => 1
  | n+1, k+1 => if k ≤ n then 1 + nodes n (k+1) + nodes n k else 1

theorem nodes_bound (n k : ℕ) : nodes n k ≤ 1 + 2*n*n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [nodes]
  | succ n ih =>
    cases k with
    | zero => simp [nodes]
    | succ k =>
      rw [nodes]
      split
      next h =>
        have pos := Nat.choose_pos h
        have a := ih k
        have b := ih (k+1)
        rw [Nat.choose_succ_succ,mul_add,Nat.mul_succ,add_mul,add_mul]
        rw [Nat.succ_eq_add_one k]
        omega
      omega

def subsets : List α → (Finset α → Option ℤ) → Option ℤ
  | [], f => f ∅
  | x::l, f => better (subsets l f) (subsets l fun A => f (insert x A))

lemma subset_spec (l : List α) (f : Finset α → Option ℤ) (c : ℤ) :
    Le (subsets l f) c ↔ ∃ A ⊆ l.toFinset, Le (f A) c := by
  induction l generalizing f with
  | nil => simp [subsets]
  | cons x l ih =>
    rw [subsets,le_better,ih,ih,List.toFinset_cons]
    constructor
    · rintro (⟨A,h,p⟩|⟨A,h,p⟩)
      · exact ⟨A,h.trans (subset_insert ..),p⟩
      exact ⟨insert x A,insert_subset_insert x h,p⟩
    rintro ⟨A,h,p⟩
    by_cases a : x ∈ A
    · refine .inr ⟨A.erase x,?_,by rwa [insert_erase a]⟩
      intro v hv
      obtain ⟨n,e⟩ := mem_erase.mp hv
      exact (mem_insert.mp (h e)).resolve_left n
    exact .inl ⟨A,fun v hv => (mem_insert.mp (h hv)).resolve_left
      (ne_of_mem_of_not_mem hv a),p⟩

theorem subsets_eq (S : Finset α) (f : Finset α → Option ℤ) :
    subsets S.toList f = best S.powerset f := by
  apply ext_cost
  intro c
  simp only [subset_spec,toList_toFinset,le_best,mem_powerset]

def choices (S : Finset α) (z : β) (put : α → β → β) : ℕ → (β → Option ℤ) → Option ℤ
  | 0, f => f z
  | k+1, f => better (choices S z put k f)
      (best S fun a => choices S z put k fun b => f (put a b))

theorem choices_eq [DecidableEq β] (S : Finset α) (z : β) (put : α → β → β)
    (k : ℕ) (f : β → Option ℤ) :
    choices S z put k f = best (sequenceSet S z put k) f := by
  induction k generalizing f with
  | zero =>
    apply ext_cost
    intro c
    simp [sequenceSet,choices,le_best]
  | succ k ih =>
    apply ext_cost
    intro c
    simp only [choices,sequenceSet,ih,le_better,le_best,mem_union,mem_image,mem_product]
    constructor
    · rintro (⟨a,h,p⟩|⟨a,h,b,hb,p⟩)
      · exact ⟨a,.inl h,p⟩
      exact ⟨_,.inr ⟨(a,b),⟨h,hb⟩,rfl⟩,p⟩
    rintro ⟨u,h,p⟩
    rcases h with a|⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
    · exact .inl ⟨u,a,p⟩
    exact .inr ⟨a,ha,b,hb,p⟩

end ATSPCore.Stream
