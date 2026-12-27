import MathProofs.DyadicRank.ReverseStack

/-! Compile a division-free formula to a register tape. Inputs are
read-only. The right subtree starts one slot higher, preserving the
left result until the binary instruction overwrites it. -/
namespace DyadicRank.Tape

inductive Formula (I : Type) where
  | lit (z : ℤ)
  | leaf (i : I)
  | node (mul : Bool) (a b : Formula I)

namespace Formula
variable {I R : Type} [CommRing R]

def value (x : I → R) : Formula I → R
  | .lit z => z
  | .leaf i => x i
  | .node m a b => if m then value x a * value x b else value x a + value x b

def size : Formula I → ℕ
  | .lit _ => 1
  | .leaf _ => 2
  | .node _ a b => size a + size b + 1

/-- Highest offset needed, with zero denoting one scratch register. -/
def peak : Formula I → ℕ
  | .lit _ | .leaf _ => 0
  | .node _ a b => max (peak a) (peak b + 1)

abbrev File (I : Type) (k : ℕ) := I ⊕ Fin (k+1)

def slot (I : Type) (k s : ℕ) : File I k :=
  .inr ⟨s % (k+1),Nat.mod_lt _ (Nat.succ_pos k)⟩

theorem slot_ne {k i j : ℕ} (I : Type) (h : i < j) (hj : j ≤ k) :
    slot I k i ≠ slot I k j := by
  intro e
  have he := congrArg Fin.val (Sum.inr.inj e)
  change i % (k+1) = j % (k+1) at he
  rw [Nat.mod_eq_of_lt (show i < k+1 by omega),Nat.mod_eq_of_lt (Nat.lt_succ_of_le hj)] at he
  exact h.ne he

def emit (k : ℕ) : Formula I → ℕ → Code (File I k)
  | .lit z, s => [(slot I k s,.const z)]
  | .leaf i, s => [(slot I k s,.const 1),(slot I k s,.mul (slot I k s) (.inl i))]
  | .node m a b, s =>
    let u := slot I k s
    let v := slot I k (s+1)
    emit k a s ++ (emit k b (s+1) ++ [(u,if m then .mul u v else .add u v)])

theorem emit_length (k : ℕ) (a : Formula I) (s : ℕ) :
    (emit k a s).length = a.size := by
  induction a generalizing s with
  | lit | leaf => rfl
  | node m a b ha hb => simp [emit,ha,hb,size,add_assoc]

variable [DecidableEq I]

theorem emit_spec (k : ℕ) (a : Formula I) (s : ℕ) (x : File I k → R) (h : s+a.peak ≤ k) :
    let y := run (emit k a s) x
    y (slot I k s) = value (fun i => x (.inl i)) a ∧
      (∀ i, y (.inl i) = x (.inl i)) ∧ ∀ j < s, y (slot I k j) = x (slot I k j) := by
  induction a generalizing s x with
  | lit z =>
    refine ⟨by simp [emit,run,eval,value],by simp [emit,run,slot],?_⟩
    intro j hj
    have hs : s ≤ k := by simpa only [peak,add_zero] using h
    simp only [emit,run,Function.update_of_ne (slot_ne I hj hs)]
  | leaf i =>
    have hs : s ≤ k := by simpa only [peak,add_zero] using h
    refine ⟨by simp [emit,run,eval,value,slot],by simp [emit,run,slot],?_⟩
    intro j hj
    simp only [emit,run,Function.update_of_ne (slot_ne I hj hs)]
  | node m a b ha hb =>
    rw [peak] at h
    let y := run (emit k a s) x
    let z := run (emit k b (s+1)) y
    obtain ⟨va,ia,sa⟩ := ha s x (by omega)
    obtain ⟨vb,ib,sb⟩ := hb (s+1) y (by omega)
    have left : z (slot I k s) = value (fun i => x (.inl i)) a :=
      (sb s (Nat.lt_succ_self s)).trans va
    have right : z (slot I k (s+1)) = value (fun i => x (.inl i)) b :=
      vb.trans (congrArg (fun v => value v b) (funext ia))
    simp only [emit,run_append,run]
    refine ⟨?_,?_,?_⟩
    · rw [Function.update_self]
      cases m
      · exact congrArg₂ (· + ·) left right
      · exact congrArg₂ (· * ·) left right
    · intro i
      rw [Function.update_of_ne (show Sum.inl i ≠ slot I k s by simp [slot])]
      exact (ib i).trans (ia i)
    · intro j hj
      rw [Function.update_of_ne (slot_ne I hj (by omega : s ≤ k))]
      exact (sb j (by omega)).trans (sa j hj)

def initial (k : ℕ) (x : I → R) : File I k → R := Sum.elim x (fun _ => 0)

/-- One stack pass followed by one multiplication per input. -/
def all (a : Formula I) (x : I → R) :=
  let y := stacked (slot I a.peak 0) (emit a.peak a 0) (initial a.peak x)
  (fun i => x i * y.2.1 (.inl i),y.2.2)

theorem all_cost (a : Formula I) (x : I → R) : (all a x).2 ≤ 5*a.size := by
  have h := (stacked_spec (slot I a.peak 0) (emit a.peak a 0) (initial a.peak x)).2.2
  rw [emit_length] at h
  exact h

variable [Fintype I]

theorem all_eq (a : Formula I) (x : I → R) (i : I) :
    (all a x).1 i = (value (jet x (mark x i)) a).snd := by
  let k := a.peak
  let u := initial k x
  let v := jet u (mark u (.inl i))
  have he : (fun j => v (.inl j)) = jet x (mark x i) := by
    funext j
    apply TrivSqZeroExt.ext <;> simp [v,u,initial,jet,mark]
  have hr := (emit_spec k a 0 v (Nat.zero_add _).le).1
  rw [he] at hr
  change u (.inl i) * (stacked (slot I k 0) (emit k a 0) u).2.1 (.inl i) = _
  rw [(stacked_spec _ _ _).2.1,profile_entry]
  exact congrArg (fun z : DualNumber R => z.snd) hr

end Formula
end DyadicRank.Tape
