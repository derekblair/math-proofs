import MathProofs.CompressedJump.PriorityOrder

/-! # Ordering a top group and accommodating a blocked first letter -/
namespace CompressedJump.Scheduler.Fast
open Batch Bulk
variable {α : Type*} {s : Data α} {A T U : List α} {H J : Int} {r : α → Int}

def high (s : Data α) (A : List α) (r : α → Int) : Int :=
  upperMax (fun a => (value s r a).toNat) A

def atLevel (s : Data α) (r : α → Int) (H : Int) (a : α) :=
  decide (0 < r a ∧ value s r a = H)

/-- Extend the comparator outside the group by tying all outsiders
below the group. It is queried only on actual members. -/
def cmp (s : Data α) (r : α → Int) (H : Int) (a b : α) :=
  !atLevel s r H b || (atLevel s r H a && s.tie b a)

def group (s : Data α) (A : List α) (r : α → Int) (H : Int) :=
  (A.filter (atLevel s r H)).mergeSort (cmp s r H)

theorem high_eq (pos : ∀ a ∈ A, 0 < r a) (top : Top A (value s r) H T)
    (ne : 0 < T.length) : high s A r = H := by
  obtain ⟨a,ma⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos ne)
  obtain ⟨m,e⟩ := (top.mem _).mp ma
  have h := pos a m
  have positive : 0 < H := by rw [← e]; unfold value heightsAt; omega
  have small : upperMax (fun a => (value s r a).toNat) A ≤ H.toNat :=
    upperMax_le.mpr fun a m => by have := top.bound a m; omega
  have big := upperMax_le.mp (le_refl (upperMax (fun a => (value s r a).toNat) A)) a m
  unfold high;omega

theorem group_top (pos : ∀ a ∈ A, 0 < r a) (nd : A.Nodup)
    (top : Top A (value s r) H T) : Top A (value s r) H (group s A r H) := by
  have e : (group s A r H).Perm (A.filter (atLevel s r H)) := List.mergeSort_perm ..
  refine ⟨e.nodup_iff.mpr (nd.filter _),fun a => ?_,top.bound⟩
  rw [e.mem_iff,List.mem_filter,atLevel,decide_eq_true_eq]
  exact and_congr_right fun m => and_iff_right (pos _ m)

theorem same_group {f : α → Int} (a : Top A f H T) (b : Top A f H U) :
    T.Perm U :=
  (List.perm_ext_iff_of_nodup a.nd b.nd).mpr fun x => (a.mem x).trans (b.mem x).symm

theorem sorted_group (ok : Correct s) (cap : ∀ a, r a ≤ s.L a) :
    (group s A r H).Pairwise (fun a b => s.key.tie b a) := by
  obtain ⟨g,ord⟩ := ok.ordered _ cap
  let rank (a) := if atLevel s r H a then g a + 1 else 0
  have eq (a b) : cmp s r H a b = true ↔ rank b ≤ rank a := by
    by_cases ma : atLevel s r H a = true <;> by_cases mb : atLevel s r H b = true <;>
      simp [cmp,rank,ma,mb]
    simp only [atLevel,decide_eq_true_eq] at ma mb
    exact ord b a mb.1 ma.1 (mb.2.trans ma.2.symm)
  have pair := List.pairwise_mergeSort (le := cmp s r H)
    (by simp only [eq];intros;omega) (by simp only [Bool.or_eq_true,eq];intros;omega)
    (A.filter (atLevel s r H))
  have valid (a) (m : a ∈ group s A r H) : atLevel s r H a = true :=
    (List.mem_filter.mp ((List.mergeSort_perm _ _).subset m)).2
  apply List.Pairwise.imp_of_mem _ pair
  intro a b ma mb co
  change s.tie b a = true
  simpa [cmp,valid a ma,valid b mb] using co

theorem self_tie (ok : Correct s) (cap : ∀ a, r a ≤ s.L a) {a} (live : 0 < r a) :
    s.key.tie a a := by
  obtain ⟨g,ord⟩ := ok.ordered _ cap
  exact (ord a a live live rfl).mpr le_rfl

variable [DecidableEq α]

def arrange (p : Option α) : List α → List α
  | a :: b :: t => if p = some a then b :: a :: t else a :: b :: t
  | t => t

theorem arrange_perm (p : Option α) (T : List α) : (arrange p T).Perm T := by
  match T with
  | [] | [_] => exact .rfl
  | a :: b :: v =>
    rw [arrange];split
    · exact .swap ..
    · exact .rfl

theorem arranged {R : α → α → Prop} (p : Option α) (nd : T.Nodup)
    (many : 2 ≤ T.length) (sorted : T.Pairwise (fun a b => R b a)) :
    Block R p (arrange p T) := by
  match T with
  | [] | [_] => simp at many
  | a :: b :: t =>
    obtain ⟨top,tail⟩ := List.pairwise_cons.mp sorted
    rw [arrange]
    split
    · next e =>
      have ab : a ≠ b := fun h => (List.nodup_cons.mp nd).1 (by simp [h])
      obtain ⟨second,rest⟩ := List.pairwise_cons.mp tail
      refine ⟨by simp [e,ab],?_,List.pairwise_cons.mpr ⟨fun x m =>
        top _ (List.mem_cons_of_mem _ m),rest⟩⟩
      intro x m free
      exact second x ((List.mem_cons.mp m).resolve_left (fun h => free (h.symm ▸ e)))
    · next e => exact ⟨e,fun x m _ => top x m,tail⟩

end CompressedJump.Scheduler.Fast
