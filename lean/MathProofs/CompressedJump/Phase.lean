import MathProofs.CompressedJump.Dominant
import MathProofs.CompressedJump.Compression
import MathProofs.CompressedJump.Trace

/-! # From active-set walks to exact greedy words -/
namespace CompressedJump.Scheduler
open Batch

variable {α : Type*} [DecidableEq α]

theorem debit (a : α) (s : List α) :
    spend (inventory (a :: s)) [a] = inventory s := by
  funext x; simp only [spend,inventory,List.count_cons]; split <;> simp

def level (k : Keys α) (w : List α) (a : α) := (k.bottom a : Int) + inventory w a

theorem level_debit (k : Keys α) (a : α) (s : List α) :
    spend (level k (a :: s)) [a] = level k s := by
  funext x
  have e := congrFun (debit a s) x
  simp only [level,spend] at e ⊢
  omega

variable [PartialOrder α] {u v A : List α} {p : Option α} {k : Keys α}

theorem active_prefix (sub : u ⊆ v) (x : α) :
    Active (inventory (u ++ v)) x ↔ Active (inventory v) x := by
  have mem (b : α) : b ∈ u ++ v ↔ b ∈ v :=
    ⟨fun m => (List.mem_append.mp m).elim (fun h => sub h) id,List.mem_append_right _⟩
  have eq (s : List α) (a : α) : Active (inventory s) a ↔ a ∈ s ∧ ∀ b, b < a → b ∉ s := by
    simp [Active,inventory,List.count_pos_iff,List.count_eq_zero]
  simp only [eq,mem]

theorem active_set (v : List α) :
    ∃ A : List α, A.Nodup ∧ A.length ≤ v.dedup.length ∧
      ∀ a, a ∈ A ↔ Active (inventory v) a := by
  classical
  let A := v.dedup.filter fun a => decide (Active (inventory v) a)
  refine ⟨A,(List.nodup_dedup _).filter _,List.length_filter_le _ _,fun a => ?_⟩
  simp only [A,List.mem_filter,List.mem_dedup,decide_eq_true_eq]
  refine ⟨And.right,fun ha => ⟨List.count_pos_iff.mp ?_,ha⟩⟩
  have := ha.1
  unfold inventory at this; omega

variable [DecidableLE α]

omit [DecidableEq α] in
theorem active_jump {r : α → Int} {x y : α} (hx : Active r x) (hy : Active r y)
    (ne : x ≠ y) : edge (some x) y = 1 := by
  have no : ¬ x ≤ y := fun le => (hy.2 x (lt_of_le_of_ne le ne)).not_gt hx.1
  simp [edge,no]

theorem phase_walk (antiSet : ∀ a, a ∈ A ↔ Active (inventory v) a)
    (nd : A.Nodup) (many : 2 ≤ A.length) (sub : u ⊆ v) {x : α} (hx : x ∈ A)
    (run : Run k (some x) (inventory (u ++ v)) u) :
    Walk k.tie true A (some x) (level k (u ++ v)) u := by
  induction u generalizing x with
  | nil => trivial
  | cons a u ih =>
    rw [List.cons_append,Run,debit] at run
    have act (b : α) : b ∈ A ↔ Active (inventory (a :: (u ++ v))) b :=
      (antiSet b).trans (active_prefix sub b).symm
    have ma := (act a).mpr run.1.1
    have j (b) (hb : b ∈ A) (ne : some x ≠ some b) : edge (some x) b = 1 :=
      active_jump ((act x).mp hx) ((act _).mp hb) (fun e => ne (by rw [e]))
    have ne : some x ≠ some a := by
      obtain ⟨b,hb,h⟩ := room nd many (some x)
      have cmp := run.1.2 b ((act b).mp hb)
      rw [j b hb h] at cmp
      intro eq; have e := Option.some.inj eq; subst a
      rw [edge_self] at cmp; omega
    rw [List.cons_append,Walk,level_debit]
    refine ⟨⟨ma,ne,fun b hb h => ?_⟩,
      ih (fun _ m => sub (List.mem_cons_of_mem _ m)) ma run.2⟩
    have cmp := run.1.2 b ((act b).mp hb)
    rw [j b hb h,j a ma ne] at cmp
    exact (cmp.resolve_left (by decide)).2

theorem sole_walk (uniq : ∀ a, Active (inventory v) a → ∀ b, Active (inventory v) b → a = b)
    {x : α} (hx : Active (inventory v) x) (sub : u ⊆ v)
    (run : Run k p (inventory (u ++ v)) u) : copies [x] u.length = u := by
  induction u generalizing p with
  | nil => rfl
  | cons a u ih =>
    rw [List.cons_append,Run,debit] at run
    have eq := uniq a ((active_prefix sub a).mp run.1.1) x hx
    rw [List.length_cons,copies_front,ih (fun _ m => sub (List.mem_cons_of_mem _ m)) run.2,eq]
    rfl

theorem pack_phase (anti : ∀ a b, k.tie a b → k.tie b a → a = b)
    (sub : u ⊆ v) (run : Run k p (inventory (u ++ v)) u)
    {q : Nat} (small : v.dedup.length ≤ q) :
    ∃ c : Code α, decode c = u ∧ Narrow (2*q) c ∧ c.length ≤ 4*q+9 := by
  cases u with
  | nil => exact ⟨[],rfl,by simp [Narrow],by simp⟩
  | cons a u =>
    obtain ⟨A,nd,sz,act⟩ := active_set v
    have ha := run
    rw [List.cons_append,Run,debit] at run
    have active := (active_prefix sub _).mp run.1.1
    have ma := (act a).mpr active
    have pos := List.length_pos_of_mem ma
    by_cases many : 2 ≤ A.length
    · have walk := phase_walk act nd many (fun _ m => sub (List.mem_cons_of_mem _ m)) ma run.2
      obtain ⟨d,e,h,l⟩ := pack_walk anti nd many walk
      exact ⟨([a],1)::d,by simp [copies,e],prepend (by simp; omega) (widen h (by omega)),
        by simp; omega⟩
    have uniq (x) (hx : Active (inventory v) x) (y) (hy : Active (inventory v) y) : x = y := by
      obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp (show A.length = 1 by omega)
      have mx := (act x).mpr hx
      have my := (act y).mpr hy
      simp at mx my; exact mx.trans my.symm
    refine ⟨[([a],(a :: u).length)],?_,narrow_cons.mpr ⟨by simp; omega,by simp [Narrow]⟩,by simp⟩
    rw [decode_cons,decode_nil,List.append_nil,sole_walk uniq active sub ha]

/-- Exact factorization, preserving the entire word and the phase-entry
choice. Each phase ends at a distinct type's final occurrence. -/
theorem pack_run (anti : ∀ a b, k.tie a b → k.tie b a → a = b)
    (run : Run k p (inventory u) u) (q : Nat) (size : u.dedup.length ≤ q) :
    ∃ c : Code α, decode c = u ∧ Narrow (2*q) c ∧ c.length ≤ (4*q+10)*u.dedup.length := by
  generalize len : u.dedup.length = n
  induction n using Nat.strong_induction_on generalizing p u with
  | h n ih =>
    by_cases emp : u = []
    · subst u; exact ⟨[],rfl,by simp [Narrow],by simp⟩
    obtain ⟨s,a,v,e,sub,out⟩ := first_final u emp
    subst u
    have le := type_bound (List.subset_append_right s (a :: v))
    rw [len] at le size
    obtain ⟨first,tail⟩ := (run_append ..).mp run
    have left : spend (inventory (s ++ a :: v)) s = inventory (a :: v) := by
      funext x; simp [spend,inventory,List.count_append]; omega
    rw [left,Run,debit] at tail
    obtain ⟨c,ec,hc,lc⟩ := pack_phase anti sub first (le.trans size)
    rw [List.dedup_cons_of_notMem out,List.length_cons] at le
    obtain ⟨d,ed,hd,ld⟩ := ih v.dedup.length (by omega) tail.2 (by omega) rfl
    refine ⟨c ++ ([a],1) :: d,by simp [copies,ec,ed],narrow_append hc
      (prepend (by simp; omega) hd),?_⟩
    have cost := Nat.mul_le_mul_left (4*q+10) le
    rw [Nat.mul_succ] at cost
    rw [List.length_append,List.length_cons]; omega

end CompressedJump.Scheduler
