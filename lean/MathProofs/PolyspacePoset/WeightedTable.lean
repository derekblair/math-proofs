import MathProofs.PolyspacePoset.FinalFrame

/-! The table has one polynomial-time transducer for a local
rewrite. Its only inputs are unary dimension and a bit stack.
The first field selects initialization or an ordinary step. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume Division
namespace Weighted

def table (k : ℕ) : Action :=
  if k = 0 then visitStep else if k = 1 then completion else
  if k = 2 then emptyStep else if k = 3 then singleStep else
  if k = 4 then splitStep else if k = 5 then checkStep else
  if k = 6 then pickStep else if k = 7 then rightStep else
  if k = 8 then joinStep else depositStep

theorem table_handles : Handles table :=
  add_rule 0 compile_visit (add_rule 1 compile_completion
    (add_rule 2 compile_empty (add_rule 3 compile_single
      (add_rule 4 compile_split (add_rule 5 compile_check
        (add_rule 6 compile_pick (add_rule 7 compile_right
          (add_rule 8 compile_join (only_rule compile_deposit)))))))))

def start (s : Sample) := putNat 1 ++ streamFields s

def Step (s : Sample) (u v : Strip) :=
  ∃ (f : ℕ) (z : Strip), u = putNat f ++ z ∧
    if 0 < f then z = streamFields s ∧ v = root s
    else ∃ (a : Value s) (k : ℕ) (r : Strip),
      z = wordFields a ++ (putNat k ++ r) ∧ table k s a r v

theorem step_init (s : Sample) : Step s (start s) (root s) :=
  ⟨1,streamFields s,rfl,by rw [ite_eq_left (by decide)]; exact ⟨rfl,rfl⟩⟩

theorem step_rule {s : Sample} {a : Value s} {k : ℕ} {u v : Strip}
    (r : table k s a u v) : Step s (state a (putNat k++u)) v :=
  ⟨0,_,rfl,by rw [ite_eq_right (by decide)]; exact ⟨a,k,u,rfl,r⟩⟩

theorem print_step {X : Type} {W : Scope X} {s : X → Sample} {u v : X → Strip}
    (m : Makes W (fun i => (s i).n)) (t : AtField W u)
    (g : ∀ i, Step (s i) (u i) (v i)) : Marked W v := by
  unfold Step at g
  choose f z e h using g
  obtain ⟨k,l⟩ := (t.eq e).scalar
  apply guarded k (fun i => 0 < f i) (fun _ => Iff.rfl)
  · let j := @Subtype.val X (fun i => 0 < f i)
    have d := subset W j
    have a (i : {i // 0 < f i}) :
        z (j i) = streamFields (s (j i)) ∧ v (j i) = root (s (j i)) := by
      have t := h i.val
      rw [ite_eq_left i.property] at t
      exact t
    exact mark_eq (print_root (s := s ∘ j) (m.pull d)
      ((field_pull l d).eq (fun i => (a i).1))) (fun i => (a i).2.symm)
  · let j := @Subtype.val X (fun i => ¬ 0 < f i)
    have d := subset W j
    have a (i : {i // ¬ 0 < f i}) : ∃ (w : Value (s (j i))) (b : ℕ) (r : Strip),
        z (j i) = wordFields w ++ (putNat b ++ r) ∧ table b (s (j i)) w r (v (j i)) := by
      have t := h i.val
      rw [ite_eq_right i.property] at t
      exact t
    choose w b r k c using a
    obtain ⟨p,t⟩ := read_residue (x := w) (m.pull d).precision ((field_pull l d).eq k)
    obtain ⟨g,t⟩ := t.scalar
    exact table_handles _ (s := s ∘ j) (a := w) (m.pull d) p t g c

end Weighted

end PolyspacePoset.Store.Physical.Builder
