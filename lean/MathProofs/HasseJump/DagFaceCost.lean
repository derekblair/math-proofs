import MathProofs.HasseJump.DagFaces

/-! # Time to recover the two masks and pack the bounded name -/
namespace HasseJump.Clique.Slots.Syntax.Shortcut
open HasseTreedepth Param
open Binary (Word)
open Orientation (Frame pts_digit)
variable {M : CostModel} {A : Type} [Code A]

private theorem digit_size (lim : ℕ) (xs : Word) :
    xs.foldl (digit lim) 0 ≤ lim := by
  induction xs using List.reverseRecOn with
  | nil => exact Nat.zero_le _
  | append_singleton xs b _ =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact min_le_left _ _

theorem pts_readBits : PTS M fun q : ℕ × Word => readBits q.1 q.2 := by
  have lim : PTS M fun q : ℕ × ℕ × Bool => q.1 := PTS.fst
  have next : PTS M fun q : ℕ × ℕ × Bool => q.2.2.toNat + 2*q.2.1 :=
    (pts_digit PTS.snd.snd').add ((PTS.const 2).mul PTS.snd.fst')
  have step : PTS M fun q : ℕ × ℕ × Bool => digit q.1 q.2.1 q.2.2 := by
    refine (lim.sub (lim.sub next)).of_eq fun q => ?_
    unfold digit
    omega
  have size : PolyIn (fun q : ℕ × Word => csize q.1) csize := PolyIn.self.mono csize_fst_le
  refine pts_foldl_gen step PTS.fst (PTS.const 0) (Frontier.pts_reverse PTS.snd) size ?_
  intro q i _
  exact Nat.succ_le_succ (digit_size q.1 (q.2.reverse.take i))

variable {E : A → Config} {U : A → Frame} {B X : A → ℕ}

theorem pts_contacts (e : PTS M E) (us : PTS M U) (x : PTS M X) (b : Bool) :
    PTS M fun a => contacts (E a) (U a) (X a) b := by
  have rows : PTS M fun q : (A × ℕ) × ℕ × ℕ => rowsOf (E q.1.1).1.lt :=
    pts_up (pts_up (e.fst'.comp pts_rowsOf))
  have y : PTS M fun q : (A × ℕ) × ℕ × ℕ => q.2.1 := PTS.snd.fst'
  have z : PTS M fun q : (A × ℕ) × ℕ × ℕ => X q.1.1 := pts_up (pts_up x)
  have contact := PTS.cond' (PTS.const b) (pts_entry rows y z) (pts_entry rows z y)
  have cmp : PTS M fun q : (A × ℕ) × ℕ × ℕ => decide (q.2.2 = q.1.2) :=
    PTS.eq' PTS.snd.snd' PTS.fst.snd'
  have hit := cmp.and' contact
  exact PTS.map₂ (F := fun a i => (U a).any fun u =>
    decide (u.2 = i) && (bif b then entry (rowsOf (E a).1.lt) u.1 (X a)
      else entry (rowsOf (E a).1.lt) (X a) u.1))
    (PTS.range' e.snd'.fst') (pts_anyB (pts_up us) hit)

theorem pts_name {R : A → ℕ × ℕ} (e : PTS M E) (us : PTS M U) (b : PTS M B)
    (r : PTS M R) : PTS M fun a => name (E a) (U a) (B a) (R a) := by
  have w := PTS.append' (pts_contacts e us r.fst' false) (pts_contacts e us r.fst' true)
  have v := (e.snd'.snd'.pair w).comp pts_readBits
  exact ((PTS.const 3).mul (r.snd'.add (e.snd'.fst'.mul v))).add b

theorem pts_decorate (e : PTS M E) (b : PTS M B) (us : PTS M U) :
    PTS M fun a => decorate (E a) (B a) (U a) :=
  PTS.map₂ (F := fun a (v : ℕ × ℕ) => (v.1,name (E a) (U a) (B a) v)) us
    (PTS.snd.fst'.pair (pts_name (pts_up e) (pts_up us) (pts_up b) PTS.snd))

end HasseJump.Clique.Slots.Syntax.Shortcut
