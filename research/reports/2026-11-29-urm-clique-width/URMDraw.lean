import URMCensus

namespace URMPortEncoding.Machine
namespace Draw

variable {α : Type} {n b : ℕ} (e : Fin n ≃ α)

/-- A uniform b-bit block is represented by its unsigned value. -/
def draw (u : Fin (2^b)) : Option α :=
  if h : u.val < n then some (e ⟨u.val,h⟩) else none

theorem reject (u : Fin (2^b)) : draw e u = none ↔ n ≤ u.val := by
  unfold draw
  split <;> simp_all

theorem ticket (fits : n ≤ 2^b) (a : α) :
    ∃! u : Fin (2^b), draw e u = some a := by
  refine ⟨⟨(e.symm a).val,lt_of_lt_of_le (e.symm a).isLt fits⟩,?_,?_⟩
  · simp [draw]
  · intro u h
    unfold draw at h
    split at h
    · rename_i k
      have eq : (⟨u.val,k⟩ : Fin n) = e.symm a :=
        e.injective ((Option.some.inj h).trans (e.apply_symm_apply a).symm)
      exact Fin.ext (congrArg (fun i : Fin n => i.val) eq)
    · contradiction

def rejected : {u : Fin (2^b) // draw e u = none} ≃ Fin (2^b - n) where
  toFun u := ⟨u.val.val - n,by
    have := (reject e u.val).mp u.property
    have := u.val.isLt
    omega⟩
  invFun i := ⟨⟨n + i.val,by omega⟩,(reject e _).mpr (Nat.le_add_right _ _)⟩
  left_inv u := by
    have h := (reject e u.val).mp u.property
    exact Subtype.ext (Fin.ext (Nat.add_sub_of_le h))
  right_inv i := Fin.ext (Nat.add_sub_cancel_left _ _)

/-- Ordered transcripts with exactly r failures before success at a. -/
theorem transcripts (fits : n ≤ 2^b) (r : ℕ) (a : α) :
    Nat.card ((Fin r → {u : Fin (2^b) // draw e u = none}) ×
      {u : Fin (2^b) // draw e u = some a}) = (2^b - n)^r := by
  classical
  obtain ⟨u,hu,one⟩ := ticket e fits a
  let last : {v : Fin (2^b) // draw e v = some a} ≃ Unit :=
    ⟨fun _ => (),fun _ => ⟨u,hu⟩,fun v => Subtype.ext (one _ v.property).symm,fun _ => rfl⟩
  rw [Nat.card_congr (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl (Fin r))
    (rejected (b := b) e)) last)]
  simp [Nat.card_eq_fintype_card]

end Draw
end URMPortEncoding.Machine
