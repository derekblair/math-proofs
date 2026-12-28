import MathProofs.DyadicRank.MomentLevelAddressWrite

/-! A completed left branch survives every write of the right
branch. Thus a single table suffices throughout the traversal. -/
noncomputable section
namespace DyadicRank.MomentLevel
variable {n : ℕ} {vs : List (Fin n)} {x : Fin n}

theorem paint_read (d : ℕ) (h : vs.Nodup) (p : List Bool) (t : Fin n → Addr) (x : Fin n) :
    (paint d vs p t).1 x = if x ∈ vs.toFinset then prepend p (address d vs x) else t x := by
  induction d generalizing vs p t with
  | zero =>
    by_cases hx : x ∈ vs.toFinset
    · rcases half_cases h hx with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · simp only [paint,stamp_read,if_pos hx,if_pos hl,if_neg hr,address,prepend,List.append_nil]
      · simp only [paint,stamp_read,if_pos hx,if_neg hl,if_pos hr,address,prepend,List.append_nil]
    · have he := hx
      rw [← halves_union vs,Finset.mem_union] at he
      obtain ⟨hl,hr⟩ := not_or.mp he
      simp only [paint,stamp_read,if_neg hx,if_neg hl,if_neg hr]
  | succ d ih =>
    by_cases he : vs = []
    · subst vs
      simp [paint]
    obtain ⟨hu,hv,_⟩ := shores h
    have child {w : List (Fin n)} (hw : w.Nodup) (q : List Bool) (u : Fin n → Addr) :
        (paint d w q u).1 x = if x ∈ w.toFinset then prepend q (address d w x) else u x := by
      apply ih
      exact hw
    by_cases hx : x ∈ vs.toFinset
    · rcases half_cases h hx with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · simp only [paint,if_neg he,child hv,child hu,if_pos hx,if_pos hl,if_neg hr,
          address,prepend_extend]
      · simp only [paint,if_neg he,child hv,if_pos hx,if_neg hl,if_pos hr,
          address,prepend_extend]
    · have hj := hx
      rw [← halves_union vs,Finset.mem_union] at hj
      obtain ⟨hl,hr⟩ := not_or.mp hj
      simp only [paint,if_neg he,child hv,child hu,if_neg hx,if_neg hl,if_neg hr]

def addresses (d : ℕ) (vs : List (Fin n)) := paint d vs [] (fun _ => ([],false))

theorem addresses_read (d : ℕ) (h : vs.Nodup) (hx : x ∈ vs) :
    (addresses d vs).1 x = address d vs x := by
  simp only [addresses,paint_read d h,if_pos (List.mem_toFinset.mpr hx),prepend,List.nil_append]

end DyadicRank.MomentLevel
