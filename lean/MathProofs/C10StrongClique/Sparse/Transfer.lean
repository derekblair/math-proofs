import MathProofs.C10StrongClique.Sparse.Minimum

/-! The support is unchanged by a permutation preserving matched
pairs, so a transfer preserves the minimum property as well. -/

namespace C10Profile.Sparse
open Ports Contacts
open C8Skeleton (Graph)

variable {V : Type} {G H : SimpleGraph V} [DecidableRel G.Adj]
    {c : Index ↪ V} {l u : Rel 1} {gs : List Graph}

def Gone (G H : SimpleGraph V) [DecidableRel G.Adj] (gs : List Graph) :=
  ∀ g ∈ gs, ∀ b : Index ↪ V, Least G H b → ¬ Model G H b (graph g) (fun _ _ => true)

theorem move {g : Graph} {w : ℕ} (m : Model G H c l u) (min : Least G H c)
    (ok : Maps l g w) (prior : Gone G H gs) (mem : g ∈ gs) : False := by
  let p : Index ↪ Index := ⟨send w,fun {i j} => ok.1 i j⟩
  have onto := Finite.surjective_of_injective p.injective
  apply prior g mem (p.trans c) (min.relabel (fun i => ⟨p i,rfl⟩))
  refine ⟨fun x y h => m.low _ _ (ok.2.2 x y h),fun _ _ _ => rfl,?_,?_⟩
  · intro i
    change H.Adj (c (send w (side i false))) (c (send w (side i true)))
    obtain ⟨j,⟨h,e⟩|⟨h,e⟩⟩ := ok.2.1 i
    · rw [h,e]; exact m.pair j
    · rw [h,e]; exact (m.pair j).symm
  · intro x y xy
    have lift (z : V) (h : ∃ i, z = c i) : ∃ i, z = (p.trans c) i := by
      obtain ⟨i,rfl⟩ := h
      obtain ⟨j,rfl⟩ := onto i
      exact ⟨j,rfl⟩
    exact (m.cover xy).imp (lift _) (lift _)

/-- A zero index encodes a path. Positive indices refer to earlier rows. -/
abbrev Table := List (ℕ × ℕ)

def Tight (gs : List Graph) (l u : Rel 1) (t : Table) :=
  (∀ x y, u x y = u y x) ∧ ∀ x y, x < y → u x y = false →
    let p := t[12*x.val+y.val]!
    if p.1 = 0 then Path l p.2 9 x y
    else p.1 - 1 < gs.length ∧ Maps (setEdge l x y true) gs[p.1 - 1]! p.2

instance (gs l u t) : Decidable (Tight gs l u t) := by unfold Tight; infer_instance

theorem enclose {t : Table} (m : Model G H c l (fun _ _ => true)) (free : Free G)
    (min : Least G H c) (prior : Gone G H gs) (cert : Tight gs l u t) :
    Model G H c l u := by
  have upper (x y : Index) (lt : x < y) (a : G.Adj (c x) (c y)) : u x y = true := by
    by_contra! bad
    have h := cert.2 x y lt (Bool.eq_false_iff.mpr bad)
    let p := t[12*x.val+y.val]!
    change (if p.1 = 0 then Path l p.2 9 x y else
      p.1 - 1 < gs.length ∧ Maps (setEdge l x y true) gs[p.1 - 1]! p.2) at h
    split at h
    · exact path9 m free h a
    have ok := h
    have mem : gs[p.1 - 1]! ∈ gs := by
      rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem ok.1]
      exact List.getElem_mem ok.1
    apply move (c := c) (u := fun _ _ => true) _ min ok.2 prior mem
    refine ⟨?_,m.high,m.pair,m.cover⟩
    intro i j b
    unfold setEdge at b
    split at b
    · rcases ‹_ ∨ _› with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact a
      · exact a.symm
    exact m.low i j b
  refine ⟨m.low,?_,m.pair,m.cover⟩
  intro x y a
  rcases lt_or_gt_of_ne (show x ≠ y from fun h => a.ne (congrArg c h)) with b|b
  · exact upper _ _ b a
  rw [cert.1]
  exact upper _ _ b a.symm

end C10Profile.Sparse
