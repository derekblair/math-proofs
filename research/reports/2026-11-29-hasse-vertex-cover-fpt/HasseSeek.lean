import HasseAddTrace

/-! Indexed read and optional overwrite of a bit. The address
is unary. On return both the array prefix and address have been
restored, the scratch stack is empty, and the return label carries
the old bit. -/
namespace HasseCounting.Stack

variable {K L : Type} (b : Bank K) (scan : L) (back exit : Bool → L)
    (edit : Bool → Bool)

def seekCode : Code K L :=
  .take b.y fun
    | some _ => .take b.x fun
      | some d => .put b.z d (.jump scan)
      | none => .halt
    | none => .take b.x fun
      | some d => .put b.x (edit d) (.jump (back d))
      | none => .halt

def restoreCode (old : Bool) : Code K L :=
  .take b.z fun
    | some d => .put b.x d (.put b.y true (.jump (back old)))
    | none => .jump (exit old)

variable [DecidableEq K] (s : Store K) (p : Program K L)

@[simp] theorem source_bank (u v w) : bank b s u v w b.x = u := by simp [bank]
@[simp] theorem index_bank (u v w) : bank b s u v w b.y = v := by simp [bank,b.xy.symm]
@[simp] theorem scratch_bank (u v w) : bank b s u v w b.z = w := by
  simp [bank,b.xz.symm,b.yz.symm]

theorem seek_forward (code : p scan = seekCode b scan back edit)
    (l r acc : List Bool) (d : Bool) :
    Trace p (some scan) (bank b s (l ++ d :: r) (List.replicate l.length true) acc)
      (some (back d)) (bank b s (edit d :: r) [] (l.reverse ++ acc)) (l.length+1) := by
  induction l generalizing acc with
  | nil =>
    refine .step ?_ .refl
    simp [code,seekCode,execute,bank_x,bank_y]
  | cons a l ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine .step ?_ (ih (a :: acc))
    simp [code,seekCode,execute,List.replicate_succ,bank_x,bank_y,bank_z]

theorem seek_return (code : ∀ d, p (back d) = restoreCode b back exit d)
    (l r : List Bool) (n : ℕ) (d : Bool) :
    Trace p (some (back d)) (bank b s r (List.replicate n true) l)
      (some (exit d)) (bank b s (l.reverse ++ r) (List.replicate (n+l.length) true) [])
      (l.length+1) := by
  induction l generalizing r n with
  | nil =>
    refine .step ?_ .refl
    simp [code,restoreCode,execute,bank_z]
  | cons a l ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show n+(l.length+1) = n+1+l.length by omega]
    refine .step ?_ (ih (a :: r) (n+1))
    simp [code,restoreCode,execute,bank_x,bank_y,bank_z,List.replicate_succ]

theorem seek_trace (go : p scan = seekCode b scan back edit)
    (ret : ∀ d, p (back d) = restoreCode b back exit d)
    (l r : List Bool) (d : Bool) :
    Trace p (some scan) (bank b s (l ++ d :: r) (List.replicate l.length true) [])
      (some (exit d)) (bank b s (l ++ edit d :: r) (List.replicate l.length true) [])
      (2*l.length+2) := by
  have f := seek_forward b scan back edit s p go l r [] d
  rw [List.append_nil] at f
  have g := seek_return b back exit s p ret l.reverse (edit d :: r) 0 d
  rw [List.reverse_reverse,List.length_reverse,zero_add] at g
  rw [show 2*l.length+2 = (l.length+1)+(l.length+1) by omega]
  exact f.append g

end HasseCounting.Stack
