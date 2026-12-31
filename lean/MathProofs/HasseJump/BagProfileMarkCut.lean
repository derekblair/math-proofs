import MathProofs.HasseJump.BagProfileAlign

/-! # Cutting a retained path for a new boundary vertex

An interval can start or end in the middle of a run of copies. At
one cut it suffices to duplicate at most one entry. In particular
the attachment of a fresh branch may split an old position in two.
-/

namespace HasseJump.Frontier.Profile.Mark

/-- The first word becomes the second by giving each position a
positive run of copies. Equal adjacent entries may be distinct positions. -/
inductive Copies {α : Type} : List α → List α → Prop
  | nil : Copies [] []
  | step {x xs ys} : Copies xs ys → Copies (x :: xs) (x :: ys)
  | more {x xs ys} : Copies (x :: xs) ys → Copies (x :: xs) (x :: ys)

/-- Reading a path from the top, either cut before the current
position, use that position on both sides or pass it on the left. -/
inductive Cut : List ℕ → List ℕ → List ℕ → Prop
  | start {w} : Cut w [] w
  | overlap {x xs} : Cut (x :: xs) [x] (x :: xs)
  | pass {x xs l r} : Cut xs l r → Cut (x :: xs) (x :: l) r

def cuts : List ℕ → List (List ℕ × List ℕ)
  | [] => [([],[])]
  | x :: xs =>
    ([],x :: xs) :: ([x],x :: xs) :: (cuts xs).map (fun p => (x :: p.1,p.2))

variable {a b w l r : List ℕ}

theorem Copies.refl {α : Type} (a : List α) : Copies a a := by
  induction a with
  | nil => exact .nil
  | cons _ _ ih => exact .step ih

theorem Copies.toBelow (h : Copies a b) : Below a b := by
  induction h with
  | nil => exact .nil
  | step _ ih => exact .step le_rfl ih
  | more _ ih => exact .right le_rfl ih

/-- A second cut in the suffix can be carried out after the first. -/
theorem Cut.extend (c : Cut w l r) (h : Copies r b) : Copies w (l ++ b) := by
  revert h
  induction c with
  | start => exact fun h => h
  | overlap => exact fun h => .more h
  | pass _ ih => exact fun h => .step (ih h)

theorem Cut.bounds (c : Cut w l r) :
    l.length ≤ w.length ∧ r.length ≤ w.length ∧
    l.length + r.length ≤ w.length + 1 := by
  induction c <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem Cut.split (l r : List ℕ) : Cut (l ++ r) l r := by
  induction l with
  | nil => exact .start
  | cons _ _ ih => exact .pass ih

theorem mem_cuts : (l,r) ∈ cuts w ↔ Cut w l r := by
  constructor
  · induction w generalizing l r with
    | nil =>
      intro h
      rw [cuts,List.mem_singleton,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact .start
    | cons x xs ih =>
      intro h
      rw [cuts,List.mem_cons,List.mem_cons,List.mem_map] at h
      rcases h with eq | eq | ⟨⟨p,q⟩,mem,eq⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact .start
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact .overlap
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact .pass (ih mem)
  intro h
  induction h with
  | @start w => cases w <;> rw [cuts] <;> exact List.mem_cons_self
  | overlap => rw [cuts]; exact List.mem_cons.mpr (.inr List.mem_cons_self)
  | pass _ ih =>
    rw [cuts]
    exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr
      (List.mem_map.mpr ⟨_,ih,rfl⟩))))

theorem cuts_length (w : List ℕ) : (cuts w).length = 2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [cuts,List.length_cons,List.length_cons,List.length_map,ih,List.length_cons]
    omega

/-- Pull a cut back along an alignment, preserving a comparison on
both sides. If the new path stands still while the old path crosses
the cut, both pieces may need the same new entry. -/
theorem Cut.replace (h : Below a b) (c : Cut b l r) :
    ∃ p q, Cut a p q ∧ Below p l ∧ Below q r := by
  induction h generalizing l r with
  | nil =>
    cases c
    exact ⟨_,_,.start,.nil,.nil⟩
  | step e f ih =>
    cases c with
    | start => exact ⟨_,_,.start,.nil,.step e f⟩
    | overlap => exact ⟨_,_,.overlap,.step e .nil,.step e f⟩
    | pass d =>
      obtain ⟨_,_,cut,g,k⟩ := ih d
      exact ⟨_,_,.pass cut,.step e g,k⟩
  | left e f ih =>
    cases c with
    | start => exact ⟨_,_,.start,.nil,.left e f⟩
    | overlap => exact ⟨_,_,.overlap,.step e .nil,.left e f⟩
    | pass d =>
      obtain ⟨_,_,cut,g,k⟩ := ih (.pass d)
      exact ⟨_,_,.pass cut,.left e g,k⟩
  | right e f ih =>
    cases c with
    | start => exact ⟨_,_,.start,.nil,.right e f⟩
    | overlap => exact ⟨_,_,.overlap,.step e .nil,.right e f⟩
    | pass d =>
      obtain ⟨_,_,cut,g,k⟩ := ih d
      cases cut with
      | start =>
        cases g
        exact ⟨_,_,.overlap,.step e .nil,k⟩
      | overlap => exact ⟨_,_,.overlap,.right e g,k⟩
      | pass t => exact ⟨_,_,.pass t,.right e g,k⟩

/-- Realize a numerical cut by copying the objects with those loads.
The suffix remains available for further repetitions. -/
theorem Cut.lift {α : Type} {xs : List α} (c : Cut w l r)
    (f : α → ℕ) (eq : xs.map f = w) :
    ∃ p q : List α, p.map f = l ∧ q.map f = r ∧
      ∀ t, Copies q t → Copies xs (p ++ t) := by
  induction c generalizing xs with
  | start => exact ⟨[],xs,rfl,eq,fun _ h => h⟩
  | overlap =>
    cases xs with
    | nil => cases eq
    | cons y ys =>
      rw [List.map_cons] at eq
      have head := (List.cons.inj eq).1
      exact ⟨[y],y :: ys,by simp only [List.map_cons,List.map_nil,head],eq,
        fun _ h => .more h⟩
  | pass _ ih =>
    cases xs with
    | nil => cases eq
    | cons y ys =>
      rw [List.map_cons] at eq
      obtain ⟨head,tail⟩ := List.cons.inj eq
      obtain ⟨p,q,a,b,g⟩ := ih tail
      exact ⟨y :: p,q,by rw [List.map_cons,head,a],b,fun t h => .step (g t h)⟩

end HasseJump.Frontier.Profile.Mark
