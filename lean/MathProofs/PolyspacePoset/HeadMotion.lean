import MathProofs.PolyspacePoset.PhysicalPath

/-! Sequential access to the data bits. A walk across a prefix
pushes the traversed bits in reverse order. The return walk is
its inverse even after a write at the destination. -/
namespace PolyspacePoset.Store.Physical
open Machine Serial

def Runs (c : Script) (l r : Strip) (b : Bool) (l' r' : Strip) (b' : Bool) :=
  l'.length+r'.length = l.length+r.length ∧
  ∀ (f : Supply) (w : ℕ) (t : Script), c.length+t.length+l.length+r.length ≤ w →
    Path f w c.length (active (c ++ t) l r b) (active t l' r' b')

variable {c d : Script} {l r u v x y : Strip} {a b z : Bool}

theorem Runs.thenRun (h : Runs c l r a u v b) (g : Runs d u v b x y z) :
    Runs (c ++ d) l r a x y z := by
  refine ⟨g.1.trans h.1,?_⟩
  intro f w t hw
  have := h.1
  rw [List.length_append] at hw
  rw [List.length_append,List.append_assoc]
  exact (h.2 f w (d++t) (by rw [List.length_append]; omega)).trans (g.2 f w t (by omega))

theorem runs_nil (l r : Strip) (b : Bool) : Runs [] l r b l r b := by
  refine ⟨rfl,?_⟩
  intro f w t hw
  rw [List.length_nil,Nat.zero_add] at hw
  exact .done hw

theorem runs_one {o : Op} (same : u.length+v.length = l.length+r.length)
    (e : ∀ (f : Supply) (t : Script), act f.issue t l r a o = active t u v b)
    (p : ∀ t : Script, port (active (o::t) l r a) = none) :
    Runs [o] l r a u v b := by
  refine ⟨same,?_⟩
  intro f w t hw
  change 1+t.length+l.length+r.length ≤ w at hw
  exact unit_step (by rw [active_slots,List.length_append]; simp only [List.length_singleton]; omega)
    (p t) (e f t) (by rw [active_slots]; omega)

theorem run_right (l r : Strip) (a b : Bool) :
    Runs [.right] l (a::r) b (a::l) r b :=
  runs_one (by simp only [List.length_cons]; omega) (fun _ _ => rfl) (fun _ => rfl)

theorem run_left (l r : Strip) (a b : Bool) :
    Runs [.left] (a::l) r b l (a::r) b :=
  runs_one (by simp only [List.length_cons]; omega) (fun _ _ => rfl) (fun _ => rfl)

def forwardBy (i : ℕ) : Script := List.replicate i .right
def backwardBy (i : ℕ) : Script := List.replicate i .left

theorem run_forward (s l r : Strip) (b : Bool) :
    Runs (forwardBy s.length) l (s ++ r) b (s.reverse ++ l) r b := by
  induction s generalizing l with
  | nil => exact runs_nil _ _ _
  | cons a s ih =>
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      forwardBy,List.replicate_succ,List.cons_append,List.nil_append] using
      (run_right l (s++r) a b).thenRun (ih (a::l))

theorem run_backward (s l r : Strip) (b : Bool) :
    Runs (backwardBy s.length) (s.reverse ++ l) r b l (s ++ r) b := by
  induction s generalizing l with
  | nil => exact runs_nil _ _ _
  | cons a s ih =>
    have e : backwardBy (s.length+1) = backwardBy s.length ++ [.left] := by
      unfold backwardBy
      rw [List.replicate_add,List.replicate_one]
    rw [List.length_cons,e,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.cons_append]
    exact (ih (a::l)).thenRun (run_left l (s++r) a b)

end PolyspacePoset.Store.Physical
