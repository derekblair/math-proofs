import LowTableAudit

namespace TripodClosurePure

def lowStep (a b acc : UInt16) (d : Nat) : UInt16 :=
  if has16 a d.toUInt64 then acc ||| xorRow b d else acc

def lowConv (a b : UInt16) : UInt16 :=
  (List.range 16).foldl (lowStep a b) 0

private theorem fold_low (audit : lowXorAudit=true) (a b : UInt16)
    (ds : List Nat) (ok : ∀ d∈ds, d<16) (k : Nat) (hk : k<16) (acc : UInt16) :
    has16 (ds.foldl (lowStep a b) acc) k.toUInt64=true ↔
      has16 acc k.toUInt64=true ∨
      ∃ d∈ds, has16 a d.toUInt64=true ∧ has16 b (k ^^^ d).toUInt64=true := by
  induction ds generalizing acc with
  | nil => simp
  | cons d ds ih =>
    have dd : d<16 := ok d (by simp)
    have rest : ∀ x∈ds, x<16 := fun x hm => ok x (by simp [hm])
    simp only [List.foldl_cons,ih rest]
    by_cases hd : has16 a d.toUInt64=true
    · simp only [lowStep,hd,if_pos,has16_or,Bool.or_eq_true,lowXor_sound audit b d k dd hk,
        List.mem_cons]
      constructor
      · rintro ((h|h)|h)
        · exact Or.inl h
        · exact Or.inr ⟨d,Or.inl rfl,hd,h⟩
        · obtain ⟨x,hx,ha,hb⟩ := h
          exact Or.inr ⟨x,Or.inr hx,ha,hb⟩
      · rintro (h|⟨x,(rfl|hx),ha,hb⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hb)
        · exact Or.inr ⟨x,hx,ha,hb⟩
    · simp only [lowStep,hd,if_neg,List.mem_cons]
      constructor
      · rintro (h|⟨x,hx,ha,hb⟩)
        · exact Or.inl h
        · exact Or.inr ⟨x,Or.inr hx,ha,hb⟩
      · rintro (h|⟨x,(rfl|hx),ha,hb⟩)
        · exact Or.inl h
        · exact (hd ha).elim
        · exact Or.inr ⟨x,hx,ha,hb⟩

theorem low_conv_exact (audit : lowXorAudit=true) (a b : UInt16) (k : Nat) (hk : k<16) :
    has16 (lowConv a b) k.toUInt64=true ↔
      ∃ d<16, has16 a d.toUInt64=true ∧ has16 b (k ^^^ d).toUInt64=true := by
  unfold lowConv
  rw [fold_low audit a b (List.range 16) (fun _ h => List.mem_range.mp h) k hk 0]
  simp [has16_nat,List.mem_range]

#print axioms low_conv_exact
end TripodClosurePure
