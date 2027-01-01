import MathProofs.HasseJump.BagLeafNumberedSize

/-! # Numbered first discoveries

A batch records exactly the newly enabled rows. The alternatives are
ordered, and the first enabled one is retained even if another one
would later become available. A prerequisite list of length zero
represents a terminal, distinct from a row without a successful rule.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered
open Finset

abbrev Entry := ℕ × List ℕ

def fresh (prev : List ℕ) (q : Line) :=
  !(decide (q.1 ∈ prev)) && accepts prev q

def record (prev : List ℕ) (q : Line) : Entry :=
  (q.1,(q.2.filter fun ks => ks.all fun j => decide (j ∈ prev)).getD 0 [])

def batch (T : Table) (prev : List ℕ) :=
  (T.filter (fresh prev)).map (record prev)

def journal (T : Table) :=
  (List.range T.length).map fun i => batch T (evaluate T i)

variable {α : Type} [DecidableEq α] {R : System α} {tag : α → ℕ}
  {vs : List α} {v : α} {prev ks : List ℕ} {S : Finset α}
  {k : Kids α} {d : ℕ}

theorem first_enabled (agree : ∀ x, tag x ∈ prev ↔ x ∈ S) (rules : List (Kids α))
    (hit : rules.find? (Kids.enabled S) = some k) :
    ((rules.map (children tag)).filter fun xs =>
      xs.all fun j => decide (j ∈ prev)).getD 0 [] = children tag k := by
  induction rules with
  | nil => cases hit
  | cons x xs ih =>
    rw [List.map_cons,List.filter_cons]
    by_cases h : x.enabled S = true
    · rw [List.find?_cons_of_pos h] at hit
      obtain rfl := Option.some.inj hit
      rw [ite_eq_left ((all_iff agree _).mpr h)]
      rfl
    rw [List.find?_cons_of_neg h] at hit
    rw [ite_eq_right (mt (all_iff agree _).mp h)]
    exact ih hit

theorem batch_iff (agree : ∀ x, tag x ∈ prev ↔ x ∈ S)
    (inj : ∀ x ∈ vs, ∀ y, tag x = tag y → x = y) :
    (tag v,ks) ∈ batch (encode R tag vs) prev ↔
      v ∈ vs ∧ v ∉ S ∧ ∃ a, pick R S v = some a ∧ children tag a = ks := by
  constructor
  · intro m
    obtain ⟨q,h,eq⟩ := List.mem_map.mp m
    obtain ⟨u,ok⟩ := List.mem_filter.mp h
    obtain ⟨x,xm,rfl⟩ := List.mem_map.mp u
    have same : x = v := inj x xm v (Prod.mk.inj eq).1
    subst x
    obtain ⟨off,on⟩ := Bool.and_eq_true_iff.mp ok
    have miss : v ∉ S := by simpa [line,agree] using off
    have yes := ((accepts_iff agree).mp on).resolve_left miss
    obtain ⟨a,f⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨xm,miss,a,f,(first_enabled agree (R.rules v) f).symm.trans (Prod.mk.inj eq).2⟩
  rintro ⟨m,miss,a,eq,rfl⟩
  have ok : accepts prev (line R tag v) = true :=
    (accepts_iff agree).mpr (.inr (by rw [eq]; rfl))
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨v,m,rfl⟩,by
    simp [fresh,ok,show (line R tag v).1 = tag v from rfl,agree,miss]⟩,
      Prod.ext rfl (first_enabled agree (R.rules v) eq)⟩

theorem journal_iff (inj : ∀ x ∈ vs, ∀ y, tag x = tag y → x = y)
    (pool : vs.toFinset = R.pool) :
    (tag v,ks) ∈ (journal (encode R tag vs)).flatten ↔
      ∃ i < vs.length, v ∈ vs ∧ v ∉ (run R i).keys ∧
        ∃ a, pick R (run R i).keys v = some a ∧ children tag a = ks := by
  rw [journal,List.mem_flatten]
  constructor
  · rintro ⟨_,h,m⟩
    obtain ⟨i,j,rfl⟩ := List.mem_map.mp h
    exact ⟨i,by simpa [encode] using j,(batch_iff (evaluate_iff inj pool i) inj).mp m⟩
  rintro ⟨i,j,h⟩
  exact ⟨_,List.mem_map.mpr ⟨i,by simpa [encode] using j,rfl⟩,
    (batch_iff (evaluate_iff inj pool i) inj).mpr h⟩

theorem earlier (R : System α) {i j : ℕ} (le : i ≤ j) : (run R i).keys ⊆ (run R j).keys := by
  induction le with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans subset_union_left

theorem enters (m : v ∈ R.pool) (hit : pick R (run R d).keys v = some k) :
    v ∈ (run R (d+1)).keys :=
  mem_union_right _ (mem_filter.mpr ⟨m,by rw [hit]; rfl⟩)

theorem discovered (h : v ∈ (run R d).keys) :
    ∃ i < d, v ∉ (run R i).keys ∧ ∃ a, pick R (run R i).keys v = some a := by
  induction d with
  | zero => exact (notMem_empty _ h).elim
  | succ d ih =>
    by_cases old : v ∈ (run R d).keys
    · obtain ⟨i,lt,u⟩ := ih old
      exact ⟨i,Nat.lt_succ_of_lt lt,u⟩
    have a := (mem_filter.mp ((mem_union.mp h).resolve_left old)).2
    exact ⟨d,Nat.lt_succ_self _,old,Option.isSome_iff_exists.mp a⟩

theorem journal_complete (inj : ∀ x ∈ vs, ∀ y, tag x = tag y → x = y)
    (pool : vs.toFinset = R.pool) :
    (∃ ks, (tag v,ks) ∈ (journal (encode R tag vs)).flatten) ↔
      ∃ j w, Builds R j v w := by
  constructor
  · rintro ⟨xs,m⟩
    obtain ⟨i,_,h,_,a,e,_⟩ := (journal_iff inj pool).mp m
    have key := enters (R := R) (v := v) (pool ▸ List.mem_toFinset.mpr h) e
    exact ⟨_,_,read_builds key⟩
  rintro ⟨_,_,b⟩
  have key := b.complete
  have m := List.mem_toFinset.mp (pool.symm ▸ contained R _ key)
  obtain ⟨i,h,off,a,e⟩ := discovered key
  have le : R.pool.card ≤ vs.length := by rw [← pool]; exact List.toFinset_card_le _
  exact ⟨_,(journal_iff inj pool).mpr ⟨i,h.trans_le le,m,off,a,e,rfl⟩⟩

end HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered
