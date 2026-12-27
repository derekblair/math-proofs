import MathProofs.HasseJump.ExtremaPacketCost

/-! # Compiling a block from its starting address

All references are names in creation order. The block can be prepared
with a dummy prefix of the right length, then appended to the real plan.
Neither the old instructions nor the child coefficients are inputs.
-/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open Extrema Extrema.Program CountProgram CountProgram.Builder
open scoped Classical
noncomputable section

abbrev Colour := Ink ℕ
abbrev Pins := Finset (Pin Colour)
abbrev Row := Key Colour
abbrev Block := Plan × Tags

def order (X : Pins) (n : ℕ) : List Row := (keys X n).toList

def blank (m : ℕ) : Plan := List.replicate m []

def locate (m : ℕ) (xs : List Row) : Row → Names :=
  (batch (blank m) (fun _ => []) xs).2

def block (m : ℕ) (xs : List Row) (f : Row → Line) : Block :=
  let z := batch (blank m) f xs
  (z.1.drop m,xs.map fun u => (addr z.1 (z.2 u).1,u.2))

private theorem same_names {p q : Plan} (e : p.length = q.length)
    (f g : Row → Line) (xs : List Row) : (batch p f xs).2 = (batch q g xs).2 := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    simp only [batch,names,batch_length,e,ih]

theorem locate_eq (p : Plan) (f : Row → Line) (xs : List Row) :
    locate p.length xs = (batch p f xs).2 :=
  same_names (by simp [blank]) _ _ _

private theorem write_eq {p q : Plan} (e : p.length = q.length) (l : Line) :
    write p l = p ++ [relative q l] := by
  simp only [write,relative,addr,e]

private theorem common_suffix {p q : Plan} (e : p.length = q.length)
    (f : Row → Line) (xs : List Row) :
    ∃ tail, (batch p f xs).1 = p ++ tail ∧ (batch q f xs).1 = q ++ tail := by
  induction xs with
  | nil => exact ⟨[],(List.append_nil _).symm,(List.append_nil _).symm⟩
  | cons u us ih =>
    obtain ⟨tail,hp,hq⟩ := ih
    let r := q ++ tail
    have eq : (p ++ tail).length = r.length := by simp only [r,List.length_append,e]
    have eq' : (write (p ++ tail) (f u)).length = (write r (f u)).length := by
      rw [write_length,write_length,eq]
    refine ⟨tail ++ [relative r (f u),relative (write r (f u)) [(0,r.length+2)]],?_,?_⟩
    · simp only [batch,hp,save]
      rw [write_eq eq',eq,write_eq eq]
      simp only [List.append_assoc,List.singleton_append]
    · simp only [batch,hq,save,r,write,List.append_assoc,List.singleton_append]

private theorem drop_blank (m : ℕ) (xs : Plan) : (blank m ++ xs).drop m = xs := by
  unfold blank
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ,List.cons_append,List.drop_succ_cons,ih]

theorem append_block (p : Plan) (xs : List Row) (f : Row → Line) :
    p ++ (block p.length xs f).1 = (batch p f xs).1 := by
  have e : p.length = (blank p.length).length := by simp [blank]
  obtain ⟨tail,hp,hq⟩ := common_suffix e f xs
  simp only [block,hp,hq,drop_blank]

theorem block_tags (p : Plan) (xs : List Row) (f : Row → Line) :
    (block p.length xs f).2 =
      xs.map fun u => (addr (batch p f xs).1 (locate p.length xs u).1,u.2) := by
  have eq := same_names (p := blank p.length) (q := p) (by simp [blank]) f f xs
  simp only [block,eq,locate_eq p f,addr,batch_length]
  simp only [blank,List.length_replicate]

end
end HasseJump.Clique.Slots.Syntax.Compiler
