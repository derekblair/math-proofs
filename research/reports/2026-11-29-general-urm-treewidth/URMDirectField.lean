import URMDirectPrefix

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control
open KeyBits (tag)
open Linker.Template (readTag read_tag)
open Sequential (pull_spec)
variable {t k : ℕ} {α : Type}

theorem complete_tag (xs : List Bool)
    (h : (readTag xs).reads = (readTag xs).value+1) :
    xs = tag (readTag xs).value (readTag xs).rest := by
  induction xs with
  | nil => simp [readTag] at h
  | cons x xs ih =>
    cases x with
    | false => rfl
    | true =>
      simp only [readTag] at h ⊢
      exact congrArg (List.cons true) (ih (Nat.succ.inj h))

/-- The typed continuation receives a slot and the original bit
field decomposition. It never compares against a regenerated tag. -/
def slot (t : ℕ) (xs : List Bool) (fallback : α)
    (f : (i : Fin (t+1)) → (ys : List Bool) → xs = tag i.val ys → α) : α :=
  let r := readTag xs
  if h : r.reads = r.value+1 ∧ r.value < t+1 then
    f ⟨r.value,h.2⟩ r.rest (complete_tag xs h.1)
  else fallback

theorem slot_eq (i : Fin (t+1)) (ys : List Bool) (fallback : α)
    (f : (j : Fin (t+1)) → (zs : List Bool) → tag i.val ys = tag j.val zs → α) :
    slot t (tag i.val ys) fallback f = f i ys rfl := by
  have h := read_tag i.val ys []
  rw [List.append_nil,List.append_nil] at h
  have good : (readTag (tag i.val ys)).reads = (readTag (tag i.val ys)).value+1 ∧
      (readTag (tag i.val ys)).value < t+1 := by rw [h]; exact ⟨rfl,i.isLt⟩
  simp only [slot,dif_pos good]
  have ext (j : Fin (t+1)) (zs : List Bool) (eq : tag i.val ys = tag j.val zs) :
      f j zs eq = f i ys rfl := by
    obtain ⟨e,u⟩ := KeyBits.tag_inj _ _ _ _ eq
    have a : i = j := Fin.ext e
    subst j
    subst zs
    rfl
  exact ext _ _ (complete_tag _ good.1)

def endpoints (k : ℕ) (xs : List Bool) :=
  let x := Sequential.pull (k+1) xs
  (x.value,(Sequential.pull (k+1) x.rest).value)

theorem endpoints_eq (e : Bus (k+1) × Bus (k+1)) : endpoints k (names e) = e := by
  have h := pull_spec (k+1) e.2 []
  rw [List.append_nil] at h
  simp only [endpoints,names,pull_spec,h,Prod.mk.eta]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.complete_tag
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.slot_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.endpoints_eq
