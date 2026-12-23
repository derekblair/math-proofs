import MathProofs.DyadicRank.PanelSlots

/-! Uniform feeds for the panel ballot, with the determinant still supplied. -/
noncomputable section
namespace DyadicRank.Cache.Slots
open Arena Route Sparse Hier
variable {n : ℕ} {h : Heap n} {p : ℕ} {N : Input n} {xs ys : List (Fin n)}

def chosenRun (α : ℕ) (h : Heap n) (p : ℕ) (xs : List (Fin n)) : Panel xs × ℕ :=
  let z := chosen h p xs
  let s := keys z.ids
  let m := decode (rowOrder xs) (winnerOrder z) (rectangleWords h p xs z)
  let g := restrictRows s m
  let b := spanBits n s.card
  let u := Bits.uniformTable α (supports h p xs) s
  (⟨z,bias b g.det,pack (rowOrder xs) (winnerOrder z) (fun i j => bias b (u.1 i j))⟩,u.2)

theorem chosenRun_spec (α : ℕ) (t : Index h p (panel N xs ys).1) :
    let z := chosen h p xs
    let s := keys z.ids
    let b := Bits.wordWidth (s.card+1) (limit (Fin n))
    let k := Nat.clog 2 (limit (Fin n)+1)
    let qs := moduli 1 (radius (Fin n) s.card)
    (chosenRun α h p xs).1 = store h p xs ∧
    (chosenRun α h p xs).2 ≤ Bits.uniformBudget xs.toFinset.card s.card b k qs.length α := by
  simp only [chosenRun,store,supports_eq t]
  generalize chosen h p xs = z
  let R := support N xs.toFinset ys.toFinset
  have hm := rectangleWords_eq t z
  obtain ⟨he,hc⟩ := Bits.uniformTable_spec α R (keys z.ids)
  refine ⟨?_,by simpa only [Fintype.card_coe] using hc⟩
  unfold R at he
  simp only [slotBoard,he,hm]
  rfl

theorem chosenRun_read (α : ℕ) (t : Index h p (panel N xs ys).1) :
    let u := (chosenRun α h p xs).1
    let s := keys u.z.ids
    let R := support N xs.toFinset ys.toFinset
    BasisFor R Finset.univ s ∧ readInt u.divisor = (gram R s).det ∧
      readBoard xs u.z u.coeffs = table R s := by
  rw [(chosenRun_spec α t).1]
  exact store_spec t

end DyadicRank.Cache.Slots
