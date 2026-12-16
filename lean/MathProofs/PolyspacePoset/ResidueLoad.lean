import MathProofs.PolyspacePoset.ResidueColumn

/-! Load the first two words of a multiply-add request in
parallel with counting their lengths. Stack five counts down
the first word and stack one counts down the second. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
namespace Division
open Volume

theorem hold_width (d : ℕ) (a : Strip) :
    Runs (.seq holdOrder (changeCount .keep .pop))
      (desk [] [] [] [] [] [] (putNat d++a)) (desk [] [] [] [] [] (dimension d) a)
      (2*d+2) := by
  suffices h : ∀ w, Runs holdOrder (desk [] [] [] [] [] w (putNat d++a))
      (desk [] [] [] [] [] (dimension d++w) (false::a)) (2*d+1) by
    have r := h []
    rw [List.append_nil] at r
    rw [show 2*d+2 = 2*d+1+1 by omega]
    exact Runs.seq r (count_step _ _ _ _ _ _)
  induction d with
  | zero => exact fun _ => Runs.exitLoop rfl
  | succ d ih =>
    intro w
    rw [put_succ,List.cons_append,dimension,List.replicate_succ',List.append_assoc,
      List.singleton_append,show 2*(d+1)+1 = 1+1+(2*d+1) by omega]
    exact Runs.again rfl (count_step _ _ _ _ _ _) (ih _)

def loadLeft := Prog.loop (live 5) (.atom ⟨.dim,fun b =>
  {dim := .pop,update := edits .keep (.push true) .keep (.push (b.getD false)) .keep .pop}⟩)
def loadSum := Prog.loop (live 1) (.atom ⟨.dim,fun b =>
  {dim := .pop,update := edits .keep .pop .keep .keep (.push (b.getD false)) .keep}⟩)

theorem load_left (u v q a : Strip) :
    Runs loadLeft (desk [] v [] q [] (dimension u.length) (u++a))
      (desk [] (dimension u.length++v) [] (u.reverse++q) [] [] a) (2*u.length+1) := by
  induction u generalizing v q with
  | nil => exact Runs.exitLoop rfl
  | cons b u ih =>
    have e : dimension (u.length+1)++v = dimension u.length++true::v := by
      rw [dimension,List.replicate_succ',List.append_assoc]; rfl
    rw [List.length_cons,e,dimension,List.replicate_succ,List.cons_append,List.reverse_cons,
      List.append_assoc,List.singleton_append,show 2*(u.length+1)+1 = 1+1+(2*u.length+1) by omega]
    refine Runs.again rfl (Runs.one ?_) (ih (true::v) (b::q))
    simp only [Rule.act,Change.act,desk,apply_edits]
    rfl

theorem load_sum (r q t a : Strip) :
    Runs loadSum (desk [] (dimension r.length) [] q t [] (r++a))
      (desk [] [] [] q (r.reverse++t) [] a) (2*r.length+1) := by
  induction r generalizing t with
  | nil => exact Runs.exitLoop rfl
  | cons b r ih =>
    rw [List.length_cons,dimension,List.replicate_succ,List.cons_append,List.reverse_cons,
      List.append_assoc,List.singleton_append,show 2*(r.length+1)+1 = 1+1+(2*r.length+1) by omega]
    refine Runs.again rfl (Runs.one ?_) (ih (b::t))
    simp only [Rule.act,Change.act,desk,apply_edits]
    rfl

end Division

end PolyspacePoset.Store.Physical.Builder
