import MathProofs.PrototypeMotifs.Distance
import Mathlib.Data.Finset.Sort

/-! Deterministic recovery with a cap even on an unsuccessful shore. -/
namespace PrototypeMotifs
open Finset

structure Host (V : Type) where
  side : V → Bool
  adj : Fields V
  rev : ∀ {x y}, y ∈ adj x → x ∈ adj y
  cross : ∀ {x y}, y ∈ adj x → side x ≠ side y

namespace Host
variable {V : Type} [LinearOrder V] (G : Host V) (k r : ℕ)

def near (x y : V) := (G.adj y).card ≤ (G.adj x).card + 2*r ∧
  (delta (G.adj x) (G.adj y)).card ≤ 2*r

instance (x y : V) : Decidable (G.near r x y) := by unfold near; infer_instance

theorem near_iff (x y : V) : G.near r x y ↔ (delta (G.adj x) (G.adj y)).card ≤ 2*r :=
  ⟨And.right,fun h => ⟨(length_cut _ _).trans (Nat.add_le_add_left h _),h⟩⟩

def pack : List V → Finset V
  | [] => ∅
  | x::xs =>
    let s := pack xs
    if s.card ≤ k ∧ ¬∃ y ∈ s, G.near r x y then insert x s else s

structure Packed (xs : List V) (s : Finset V) : Prop where
  sub : ∀ x ∈ s, x ∈ xs
  cap : s.card ≤ k+1
  far : ∀ x ∈ s, ∀ y ∈ s, G.near r x y → x = y
  cover : s.card ≤ k → ∀ x ∈ xs, ∃ y ∈ s, G.near r x y

theorem packed (xs : List V) : G.Packed k r xs (G.pack k r xs) := by
  induction xs with
  | nil => simp [pack]; constructor <;> simp
  | cons x xs ih =>
    let s := G.pack k r xs
    rw [pack]
    split
    next h =>
      have p : s.card ≤ k := h.1
      refine ⟨fun y hy => ?_,(card_insert_le x s).trans (Nat.succ_le_succ p),?_,?_⟩
      · rcases mem_insert.mp hy with rfl|hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih.sub _ hy)
      · intro u hu v hv t
        rcases mem_insert.mp hu with rfl|hu1 <;> rcases mem_insert.mp hv with rfl|hv1
        · rfl
        · exact (h.2 ⟨v,hv1,t⟩).elim
        · exact (h.2 ⟨u,hu1,(G.near_iff _ _ _).mpr (by rw [delta_swap]; exact t.2)⟩).elim
        · exact ih.far u hu1 v hv1 t
      · intro _ u hu
        rcases List.mem_cons.mp hu with rfl|hu
        · exact ⟨_,mem_insert_self _ _,(G.near_iff _ _ _).mpr (by simp [delta])⟩
        · obtain ⟨v,hv,t⟩ := ih.cover p u hu
          exact ⟨v,mem_insert_of_mem hv,t⟩
    next h =>
      refine ⟨fun y hy => List.mem_cons_of_mem _ (ih.sub _ hy),ih.cap,ih.far,?_⟩
      intro p u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact by_contra fun z => h ⟨p,z⟩
      · exact ih.cover p u hu

variable [Fintype V] (b : Bool)

def shore := univ.filter fun x => G.side x = b
omit [LinearOrder V] in
@[simp] theorem in_shore (x : V) : x ∈ G.shore b ↔ G.side x = b := by simp [shore]

def reps := G.pack k r ((G.shore b).sort (· ≤ ·))

theorem reps_sub : G.reps k r b ⊆ G.shore b :=
  fun _ h => (mem_sort _).mp ((G.packed k r _).sub _ h)

def rep (x : V) :=
  let s := (G.reps k r b).filter (G.near r x)
  if h : s.Nonempty then s.min' h else x

theorem close (x : V) : (delta (G.adj x) (G.adj (G.rep k r b x))).card ≤ 2*r := by
  unfold rep
  dsimp only
  split
  next h => exact (mem_filter.mp (min'_mem _ h)).2.2
  next => simp [delta]

theorem assigned (p : (G.reps k r b).card ≤ k) {x : V} (h : x ∈ G.shore b) :
    G.rep k r b x ∈ G.reps k r b := by
  obtain ⟨v,a,t⟩ := (G.packed k r _).cover p x ((mem_sort _).mpr h)
  have e : ((G.reps k r b).filter (G.near r x)).Nonempty := ⟨v,mem_filter.mpr ⟨a,t⟩⟩
  simp only [rep,dite_eq_left e]
  exact (mem_filter.mp (min'_mem _ e)).1

def errors (C : Fields V) (x : V) :=
  if x ∈ G.shore b then delta (G.adj x) (C x) else ∅

def edits := G.errors b (G.adj ∘ G.rep k r b)

theorem edits_small (x : V) : (G.edits k r b x).card ≤ 2*r := by
  unfold edits errors
  split
  · exact G.close k r b x
  · simp

theorem other (p : (G.reps k r b).card ≤ k) (x y : V) (h : y ∈ G.edits k r b x) :
    y ∉ G.shore b := by
  simp only [edits,errors,Function.comp_apply] at h
  split at h
  next hx =>
    have hr := G.reps_sub k r b (G.assigned k r b p hx)
    intro hy
    rcases mem_union.mp h with l|l
    · exact G.cross (mem_sdiff.mp l).1 (((G.in_shore _ _).mp hx).trans ((G.in_shore _ _).mp hy).symm)
    · exact G.cross (mem_sdiff.mp l).1 (((G.in_shore _ _).mp hr).trans ((G.in_shore _ _).mp hy).symm)
  next => simp at h

end Host
end PrototypeMotifs
