import MathProofs.HasseJump.OrientPalette
import MathProofs.HasseJump.Preprocess

/-! # Vertex lists on the orientation stack

A stored row contains the vertex name and its current input colour.
The two extra bits are reconstructed only when a fork reads its children.
-/
namespace HasseJump.Clique.Slots.Syntax.Orientation
open HasseTreedepth Param
abbrev Frame := List (ℕ × ℕ)
abbrev Faces := List (ℕ × Label)

def repaint (i j : ℕ) (xs : Frame) : Frame :=
  xs.map fun a => (a.1,Term.recode i j a.2)

def outside {A : Type} (P : PosetCode) (xs : List (ℕ × A)) (x : ℕ) :=
  (List.range P.N).any fun z =>
    (xs.all fun a => decide (a.1 ≠ z)) && entry (coverRows P) x z

def faces (P : PosetCode) (b : Bool) (xs : Frame) : Faces :=
  xs.map fun a => (a.1,a.2,b,outside P xs a.1)

variable {A B K : Type} [DecidableEq K] {n k : ℕ}

structure Displays (c : K → A) (t : Term (Fin n) K) (xs : List (ℕ × A)) : Prop where
  has : ∀ x ∈ t.verts, (x.val,c (t.color x)) ∈ xs
  origin : ∀ a ∈ xs, ∃ x ∈ t.verts, (x.val,c (t.color x)) = a

variable {c : K → A} {l r : Term (Fin n) K} {xs ys : List (ℕ × A)}

theorem Displays.join (hl : Displays c l xs) (hr : Displays c r ys)
    (sep : ∀ x ∈ l.verts, x ∉ r.verts) :
    Displays c (.fork l r) (xs ++ ys) := by
  constructor
  · intro x hx
    rw [Term.verts,Finset.mem_union] at hx
    rw [Term.color,List.mem_append]
    rcases hx with a | b
    · rw [ite_eq_left a]
      exact Or.inl (hl.has x a)
    · rw [ite_eq_right (fun h => sep x h b)]
      exact Or.inr (hr.has x b)
  · intro a ha
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨x,hx,rfl⟩ := hl.origin a h
      exact ⟨x,Finset.mem_union_left _ hx,by rw [Term.color,ite_eq_left hx]⟩
    · obtain ⟨x,hx,rfl⟩ := hr.origin a h
      exact ⟨x,Finset.mem_union_right _ hx,by rw [Term.color,ite_eq_right (fun e => sep x e hx)]⟩

theorem Displays.transform {J : Type} [DecidableEq J] {u : Term (Fin n) J}
    (h : Displays c l xs) (d : J → B) (f : ℕ × A → B) (support : u.verts = l.verts)
    (eq : ∀ x ∈ l.verts, d (u.color x) = f (x.val,c (l.color x))) :
    Displays d u (xs.map fun a => (a.1,f a)) := by
  constructor
  · intro x hx
    rw [support] at hx
    exact List.mem_map.mpr ⟨_,h.has x hx,by rw [eq x hx]⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨x,hx,rfl⟩ := h.origin b hb
    exact ⟨x,by rw [support]; exact hx,by rw [eq x hx]⟩

theorem Displays.paint {t : Term (Fin n) (Fin k)} {us : Frame}
    (h : Displays Fin.val t us) (i j : Fin k) :
    Displays Fin.val (.paint i j t) (repaint i.val j.val us) := by
  refine h.transform (u := .paint i j t) Fin.val (fun a => Term.recode i.val j.val a.2) rfl ?_
  intro x _
  simp only [Term.color,Term.recode,Fin.val_inj]
  split <;> rfl

variable {P : PosetCode} {t : Term (Fin P.N) K}

theorem Displays.outside_eq (h : Displays c t xs) (x : Fin P.N) :
    outside P xs x.val = sends (Covers P.rel) t.verts x := by
  have absent (z : Fin P.N) :
      (xs.all fun a => decide (a.1 ≠ z.val)) = true ↔ z ∉ t.verts := by
    rw [List.all_eq_true]
    constructor
    · intro all hz
      exact of_decide_eq_true (all _ (h.has z hz)) rfl
    · intro hz a ha
      obtain ⟨y,hy,rfl⟩ := h.origin a ha
      exact decide_eq_true (fun e => hz ((show y = z from Fin.ext e) ▸ hy))
  apply Bool.eq_iff_iff.mpr
  rw [outside,List.any_eq_true,sends_iff]
  constructor
  · rintro ⟨j,hj,test⟩
    let z : Fin P.N := ⟨j,List.mem_range.mp hj⟩
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp test
    refine ⟨z,(absent z).mp a,?_⟩
    exact (coversB_eq_true P.rel).mp ((entry_coverRows P x z).symm.trans b)
  · rintro ⟨z,hz,arc⟩
    refine ⟨z.val,List.mem_range.mpr z.isLt,?_⟩
    rw [Bool.and_eq_true,absent z,entry_coverRows P x z,coversB_eq_true]
    exact ⟨hz,arc⟩

theorem Displays.faces_eq {v : Term (Fin P.N) (Fin k)} {u : Directed P.N k}
    {us : Frame} {b : Bool} (h : Displays Fin.val v us)
    (ok : Tracks (Covers P.rel) v b u) : Displays widen u (faces P b us) := by
  refine h.transform (u := u) widen (fun a => (a.2,b,outside P us a.1)) ok.support ?_
  intro x hx
  rw [ok.colors x hx]
  exact congrArg (fun d => ((v.color x).val,b,d)) (h.outside_eq (P := P) x).symm

end HasseJump.Clique.Slots.Syntax.Orientation
