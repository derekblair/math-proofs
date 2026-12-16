import MathProofs.PolyspacePoset.Uniform

/-! A nested family of sets of deadlines. At each prefix the new
core letter must be later than every other letter currently due. -/
namespace PolyspacePoset.Volume
open Finset
variable {α : Type} [DecidableEq α]

def race (A : Finset α → Finset α) (v : List α) : Finset α → List α → Prop
  | _, [] => True
  | S, x::w => peak (A (insert x S)) x v ∧ race A v (insert x S) w

noncomputable def flag (p : Prop) : ℚ := by classical exact if p then 1 else 0

theorem flag_yes {p : Prop} (h : p) : flag p = 1 := by simp [flag,h]
theorem flag_no {p : Prop} (h : ¬p) : flag p = 0 := by simp [flag,h]
theorem flag_and (p q : Prop) : flag (p ∧ q) = flag p * flag q := by
  by_cases h : p <;> by_cases k : q <;> simp [flag,h,k]

variable (A : Finset α → Finset α) (t : Form α)

def reciprocal (S : Finset α) (w : List α) :=
  ((denominators t S w).map fun d : ℕ => (d:ℚ)⁻¹).prod

theorem reciprocal_snoc (S : Finset α) (w : List α) (x : α) :
    reciprocal t S (w ++ [x]) =
      (degree t (insert x (S ∪ w.toFinset)):ℚ)⁻¹ * reciprocal t S w := by
  induction w generalizing S with
  | nil => simp [reciprocal,denominators]
  | cons z w ih =>
    unfold reciprocal at *
    simp only [List.cons_append,denominators,List.map_cons,List.prod_cons,ih,List.toFinset_cons,
      insert_union,union_insert]
    ring

theorem race_snoc (v : List α) (S : Finset α) (w : List α) (x : α) :
    race A v S (w ++ [x]) ↔ peak (A (insert x (S ∪ w.toFinset))) x v ∧ race A v S w := by
  induction w generalizing S with
  | nil => simp [race]
  | cons z w ih =>
    simp only [List.cons_append,race,ih,List.toFinset_cons,insert_union,union_insert,and_left_comm]

structure ActiveSets (H : Finset α) : Prop where
  incl : ∀ S, S ⊆ A S
  mono : Monotone A
  apart : ∀ S ⊆ H, ∀ x ∈ H, x ∈ A S → x ∈ S
  size : ∀ S ⊆ H, (A S).card = degree t S

variable {H : Finset α} {A t}

theorem race_local (mono : Monotone A) (inc : ∀ S, S ⊆ A S) (w : List α) (S : Finset α) :
    LocalOn (A (S ∪ w.toFinset)) (fun v => flag (race A v S w)) := by
  induction w generalizing S with
  | nil => exact fun _ _ _ => rfl
  | cons x w ih =>
    intro u v e
    rw [List.toFinset_cons,union_insert,← insert_union] at e
    have eq := ih (insert x S) u v e
    have f (y) (hy : y ∈ A (insert x S)) := e y (mono subset_union_left hy)
    simp only [race,flag_and,eq]
    by_cases hx : x ∈ A (insert x S)
    · have same : peak (A (insert x S)) x u ↔ peak (A (insert x S)) x v := by
        unfold peak
        simp only [f x hx]
        exact ⟨fun y i hi k => by rw [← f i hi]; exact y i hi k,
          fun y i hi k => by rw [f i hi]; exact y i hi k⟩
      rw [same]
    · exact False.elim (hx (inc _ (mem_insert_self ..)))

theorem prefix_average (h : ActiveSets A t H) {w : List α} (hn : w.Nodup)
    (sub : w.toFinset ⊆ H) :
    Average (A w.toFinset) (fun v => flag (race A v ∅ w)) (reciprocal t ∅ w) := by
  induction w using List.reverseRecOn with
  | nil =>
    intro P _
    simp [race,flag_yes,reciprocal,denominators,card_arrangements]
  | append_singleton w x ih =>
    have ne : x ∉ w.toFinset := fun k => (List.nodup_append.mp hn).2.2
      x (List.mem_toFinset.mp k) x (by simp) rfl
    rw [List.toFinset_append,List.toFinset_cons,List.toFinset_nil,union_insert,union_empty] at sub ⊢
    have sw : w.toFinset ⊆ H := (subset_insert x _).trans sub
    have sx := sub (mem_insert_self x _)
    have inc : A w.toFinset ⊆ (A (insert x w.toFinset)).erase x :=
      subset_erase.mpr ⟨h.mono (subset_insert ..),fun e => ne (h.apart _ sw _ sx e)⟩
    have smaller := ih (List.nodup_append.mp hn).1 sw
    have loc := race_local h.mono h.incl w ∅
    rw [empty_union] at loc
    have avg := Average.step (S := A (insert x w.toFinset)) (x := x)
      (F := fun v => flag (race A v ∅ w)) (r := reciprocal t ∅ w)
      (fun P k => smaller P (inc.trans k)) (fun u v e => loc u v (fun y hy => e y (inc hy)))
      (h.incl _ (mem_insert_self ..))
    rw [reciprocal_snoc,empty_union,← h.size _ sub]
    have eq : (fun v => flag (race A v ∅ (w ++ [x]))) =
        peakStep (A (insert x w.toFinset)) x (fun v => flag (race A v ∅ w)) := by
      funext v
      rw [race_snoc,empty_union,flag_and]
      by_cases k : peak (A (insert x w.toFinset)) x v <;> simp [peakStep,k,flag]
    rwa [eq]

end PolyspacePoset.Volume
