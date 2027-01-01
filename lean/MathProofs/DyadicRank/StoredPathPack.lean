import MathProofs.DyadicRank.StoredPathExtend

/-! The physical scan starts at the last occurrence, just as in the
logical packer. Every duplicate decision uses the current tree. -/
noncomputable section
namespace DyadicRank.StoredPath
open Route (Row Good insertKey)
variable {n A : ℕ} {s : Heap} {ok : Fin n → Bool} {m : Option ℕ}

def pack (A : ℕ) (m : Option ℕ) (s : Heap) : List (Fin n) → Line
  | [] => ⟨0,0,s⟩
  | v::vs => extend A m v (pack A m s vs)

theorem mono (r : Row n) (v : Fin n) (a : Bool) :
    r.cost ≤ (insertKey v a r).cost := by
  dsimp only [insertKey]
  split <;> simp only <;> omega

theorem pack_spec (hn : n ≤ 2^A) (hf : FilterAt A s m ok)
    (vs : List (Fin n)) (hm : Room A s (Route.pack ok vs).cost) :
    let z := pack A m s vs
    let r := Route.pack ok vs
    Step A s z.heap r.cost ∧ RowAt A z.heap r z.seen z.keys := by
  induction vs with
  | nil => exact ⟨Step.refl A s,empty _ _ _⟩
  | cons v vs ih =>
    let r := Route.pack ok vs
    have hl := mono r v (ok v)
    obtain ⟨hs,hr⟩ := ih (hm.less hl)
    have ha := Nat.add_sub_of_le hl
    obtain ⟨ht,hu⟩ := extend_spec hn v hr (hf.keep hs) (Route.pack_spec ok vs).1
      (hs.next (hm.less ha.le))
    exact ⟨(hs.thenDo ht).more ha.le,hu⟩

end DyadicRank.StoredPath
