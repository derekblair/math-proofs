import MathProofs.HasseJump.BagIncidenceCode
import MathProofs.HasseJump.GridBlocks

/-! # Numbering both levels of an incidence order

The lower vertices come first. The upper vertex of (i,j) has number
n + j + n*i. Reading an entry uses just arithmetic and one graph bit.
-/

namespace HasseJump.Frontier.Exact.Incidence.Coded
open HasseTreedepth Param
open HasseJump.Clique.Grid (pack unpack)

def serial {n : ℕ} : Points (Fin n) → Fin (n+n*n)
  | .inl x => ⟨x.val, x.isLt.trans_le (Nat.le_add_right _ _)⟩
  | .inr p => ⟨n + (pack p.1 p.2).val, Nat.add_lt_add_left (pack p.1 p.2).isLt _⟩

theorem serial_injective (n : ℕ) : Function.Injective (serial (n := n)) := by
  rintro (x | ⟨i,j⟩) (y | ⟨a,b⟩) h <;> have e := congrArg Fin.val h
  · exact congrArg Sum.inl (Fin.ext e)
  · change x.val = n + (pack a b).val at e
    omega
  · change n + (pack i j).val = y.val at e
    omega
  · change n + (pack i j).val = n + (pack a b).val at e
    have eq : (pack i j).val = (pack a b).val := Nat.add_left_cancel e
    have first := congrArg (fun z => z / n) eq
    have second := congrArg (fun z => z % n) eq
    simp only [(unpack i j).1,(unpack a b).1] at first
    simp only [(unpack i j).2,(unpack a b).2] at second
    exact congrArg Sum.inr (Prod.ext (Fin.ext first) (Fin.ext second))

noncomputable def numbering (n : ℕ) : Points (Fin n) ≃ Fin (n+n*n) :=
  Equiv.ofBijective (serial (n := n))
    ((Fintype.bijective_iff_injective_and_card (serial (n := n))).mpr
      ⟨serial_injective n,by simp [Points,Fintype.card_sum,Fintype.card_prod]⟩)

variable (R : ℕ → ℕ → Bool) (n : ℕ)

def relation (x y : Fin n) := R x.val y.val = true

def cell (x y : ℕ) : Bool :=
  let i := (y-n) / n
  let j := (y-n) % n
  decide (x < n) && decide (n ≤ y) && (decide (x = i) || (R i j && decide (x = j)))

def code : PosetCode := ⟨n+n*n, fun x y => cell R n x.val y.val⟩

theorem cell_iff (a b : Points (Fin n)) :
    (code R n).rel (serial a) (serial b) ↔ lt (relation R n) a b := by
  change cell R n (serial a).val (serial b).val = true ↔ _
  rcases a with x | p
  · rcases b with y | ⟨i,j⟩
    · simp [cell,serial,lt,not_le.mpr y.isLt]
    · have left := (unpack i j).1
      have right := (unpack i j).2
      by_cases bit : R i.val j.val = true <;>
        simp [cell,serial,lt,endpoint,relation,x.isLt,left,right,bit,Fin.ext_iff]
  · have high : ¬ (serial (.inr p)).val < n := not_lt.mpr (Nat.le_add_right _ _)
    cases b <;> simp [cell,high,lt]

theorem read (x y : Fin (n+n*n)) :
    (code R n).rel x y ↔ lt (relation R n) ((numbering n).symm x) ((numbering n).symm y) := by
  have h := cell_iff R n ((numbering n).symm x) ((numbering n).symm y)
  change (code R n).rel (numbering n ((numbering n).symm x))
    (numbering n ((numbering n).symm y)) ↔ _ at h
  simpa only [Equiv.apply_symm_apply] using h

def lower : ShortOrder :=
  ⟨⟨code R n,PosetCode.isPoset_of_equiv (P := code R n) (lt := lt (relation R n))
    (numbering n).symm (read R n)⟩,
    PosetCode.height_le_of_equiv (P := code R n) (lt := lt (relation R n))
      (numbering n).symm (read R n) (height (relation R n))⟩

theorem lower_iff {k : ℕ} (room : 2 ≤ k) :
    TreewidthLE (HasseAdj (lower R n).val.code.rel) k ↔ TreewidthLE (relation R n) k := by
  rw [← iff_width (relation R n) room]
  let e := (numbering n).symm
  have adj (x y) : HasseAdj (code R n).rel x y ↔ HasseAdj (lt (relation R n)) (e x) (e y) :=
    or_congr (covers_comap (lt := lt (relation R n)) (lt' := (code R n).rel) e (read R n))
      (covers_comap (lt := lt (relation R n)) (lt' := (code R n).rel) e (read R n))
  constructor
  · intro h
    refine treewidthLE_comap e.symm ?_ h
    intro x y edge
    apply (adj _ _).mpr
    simpa only [Equiv.apply_symm_apply] using edge
  · exact treewidthLE_comap e (fun x y => (adj x y).mp)

end HasseJump.Frontier.Exact.Incidence.Coded
