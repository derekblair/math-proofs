import MathProofs.HasseJump.AnchorLabels

/-! # The labelled and numbered generators agree in both directions -/

namespace HasseJump.AnchorOrder

theorem no_leaf_target (q : Data) (i j : ℕ) (h : cutoff q ≤ j) : arc q i j = false := by
  have a : ¬ j < q.1 := Nat.not_lt.mpr ((Nat.le_add_right q.1 q.2.1.length).trans h)
  have b := Nat.not_lt.mpr h
  by_cases x : i < q.1
  · simp [arc,x,a,b]
  · by_cases y : i < cutoff q
    · simp [arc,x,y,a]
    · simp [arc,x,y,b]

namespace Family
variable {K m : ℕ} {E : Type} (F : Family K E) (r : E ≃ Fin m) (p T : ℕ)

def core : (Fin K ⊕ E) → (Fin K ⊕ E) → Prop
  | .inl i, .inl j => i.val + 1 = j.val
  | .inl i, .inr e => F.src e = i
  | .inr e, .inl j => F.dst e = some j
  | .inr _, .inr _ => False

theorem core_iff (h : F.Forward) (a b : Fin K ⊕ E) :
    arc (F.data r p T) (F.key r p T a).val (F.key r p T b).val = true ↔ F.core a b := by
  have start : (F.data r p T).1 = K := rfl
  have low (e : E) : ¬ K + (r e).val < K := by omega
  have high (e : E) : K + (r e).val < cutoff (F.data r p T) :=
    (F.index r p T (.inr e)).isLt
  rcases a with i|e <;> rcases b with j|f
  · change arc (F.data r p T) i.val j.val = true ↔ i.val + 1 = j.val
    rw [arc,start,decide_eq_true i.isLt,Bool.cond_true,decide_eq_true j.isLt,
      Bool.cond_true,decide_eq_true_eq]
  · change arc (F.data r p T) i.val (K + (r f).val) = true ↔ F.src f = i
    rw [arc,start,decide_eq_true i.isLt,Bool.cond_true,decide_eq_false (low f),
      Bool.cond_false,decide_eq_true (high f),Bool.true_and,window_at,decide_eq_true_eq]
    exact ⟨Fin.ext,congrArg Fin.val⟩
  · change arc (F.data r p T) (K + (r e).val) j.val = true ↔ F.dst e = some j
    rw [arc,start,decide_eq_false (low e),Bool.cond_false,decide_eq_true (high e),
      Bool.cond_true,decide_eq_true j.isLt,Bool.true_and,window_at,Bool.and_eq_true,
      decide_eq_true_eq,decide_eq_true_eq]
    exact F.exit_iff h e j
  · change arc (F.data r p T) (K + (r e).val) (K + (r f).val) = true ↔ False
    rw [arc,start,decide_eq_false (low e),Bool.cond_false,decide_eq_true (high e),
      Bool.cond_true,decide_eq_false (low f)]
    simp

variable [Fintype E]

def generator : F.Label p T → F.Label p T → Prop
  | .inl a, .inl b => F.core a b
  | .inr l, .inl b => l.1 = b
  | _, .inr _ => False

theorem leaf_owner (a : Fin K ⊕ E) (l : Fin (F.children p T a)) :
    owner (F.data r p T) (F.labels r p T (.inr ⟨a,l⟩)).val = (F.key r p T a).val := by
  let s := F.slots r p T a l
  change (F.data r p T).2.2.getD
    (cutoff (F.data r p T) + s.val.val - cutoff (F.data r p T)) 0 = _
  rw [Nat.add_sub_cancel_left,List.getD_eq_getElem _ _ s.val.isLt]
  exact s.property

theorem generator_iff (h : F.Forward) (x y : F.Label p T) :
    edge (F.data r p T) (F.labels r p T x) (F.labels r p T y) ↔ F.generator p T x y := by
  rcases y with b|⟨b,l⟩
  · rcases x with a|⟨a,l⟩
    · exact F.core_iff r p T h a b
    · let i := (F.labels r p T (.inr ⟨a,l⟩)).val
      have le : cutoff (F.data r p T) ≤ i := Nat.le_add_right _ _
      have low := (Nat.le_add_right (F.data r p T).1 (F.data r p T).2.1.length).trans le
      change arc (F.data r p T) i (F.key r p T b).val = true ↔ a = b
      rw [arc,decide_eq_false (Nat.not_lt.mpr low),Bool.cond_false,
        decide_eq_false (Nat.not_lt.mpr le),Bool.cond_false,
        decide_eq_true (F.key r p T b).isLt,Bool.true_and,decide_eq_true_eq]
      rw [show owner (F.data r p T) i = (F.key r p T a).val from F.leaf_owner r p T a l]
      exact ⟨fun eq => (F.key r p T).injective (Fin.ext eq),
        fun eq => congrArg (fun v => (F.key r p T v).val) eq⟩
  · have le : cutoff (F.data r p T) ≤ (F.labels r p T (.inr ⟨b,l⟩)).val :=
      Nat.le_add_right _ _
    rw [edge,no_leaf_target _ _ _ le]
    cases x <;> simp [generator]

end Family
end HasseJump.AnchorOrder
