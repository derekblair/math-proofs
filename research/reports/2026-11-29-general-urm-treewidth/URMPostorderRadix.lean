import URMPostorderBank

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
variable {b n m : ℕ}

/-- Pack fields arithmetically. The inverse reads digits by division
and remainder. Neither direction enumerates the candidate space. -/
def pairRank {α β : Type} (e : α ≃ Fin n) (f : β ≃ Fin m) : α × β ≃ Fin (n*m) :=
  (Equiv.prodCongr e f).trans finProdFinEquiv

def arrayRank {α β : Type} (e : α ≃ Fin n) (f : β ≃ Fin m) :
    (α → β) ≃ Fin (m^n) :=
  (e.arrowCongr f).trans finFunctionFinEquiv

def radix (b n m : ℕ) :=
  2^b * (2^b * (((b+n)*(b+n))^m * (2^m * (b+m+1)^(b+m))))

def rowRank (b n m : ℕ) : Row b n m ≃ Fin (radix b n m) :=
  let bits := arrayRank (Equiv.refl (Fin b)) finTwoEquiv.symm
  let v : Vertex b n ≃ Fin (b+n) := finSumFinEquiv
  let edges := arrayRank (Equiv.refl (Fin m)) (pairRank v v)
  let flags := arrayRank (Equiv.refl (Fin m)) finTwoEquiv.symm
  let ranks : Fin (Fintype.card (Token b m) + 1) ≃ Fin (b+m+1) :=
    finCongr (by simp [Token])
  let tokens : Token b m ≃ Fin (b+m) := finSumFinEquiv
  pairRank bits (pairRank bits (pairRank edges (pairRank flags (arrayRank tokens ranks))))

def spanSize (b : ℕ) := (4*b+2)^(15*b)

theorem radix_le (hn : n ≤ 3*b) (hm : m ≤ 3*b) : radix b n m ≤ spanSize b := by
  have h := layer_bound hn hm
  rwa [Fintype.card_congr (rowRank b n m), Fintype.card_fin] at h

abbrev Fields (b : ℕ) := Fin (3*b+1) × Fin (3*b+1) × Fin (spanSize b)
def fieldCount (b : ℕ) := (3*b+1)*((3*b+1)*spanSize b)

def fieldRank (b : ℕ) : Fields b ≃ Fin (fieldCount b) :=
  pairRank (Equiv.refl _) (pairRank (Equiv.refl _) (Equiv.refl _))

theorem fieldCount_le (b : ℕ) : fieldCount b ≤ 2^stateBits b := by
  apply le_trans _ (states_power b)
  calc
    _ ≤ (4*b+2)*((4*b+2)*spanSize b) := by unfold fieldCount; gcongr <;> omega
    _ = states b := by unfold states spanSize; rw [pow_add]; ring

def fields (c : Candidates b) : Fields b :=
  (c.1, c.2.1, Fin.castLE (radix_le (Nat.le_of_lt_succ c.1.isLt)
    (Nat.le_of_lt_succ c.2.1.isLt)) (rowRank b c.1.val c.2.1.val c.2.2))

def unpack (p : Fields b) : Option (Candidates b) :=
  if h : p.2.2.val < radix b p.1.val p.2.1.val then
    some ⟨p.1,p.2.1,(rowRank b p.1.val p.2.1.val).symm ⟨p.2.2.val,h⟩⟩
  else none

theorem unpack_fields (c : Candidates b) : unpack (fields c) = some c := by
  rcases c with ⟨i,j,x⟩
  rw [unpack]
  split
  · exact congrArg (fun y => some (⟨i,j,y⟩ : Candidates b)) ((rowRank b i.val j.val).symm_apply_apply x)
  next h => exact (h (rowRank b i.val j.val x).isLt).elim

def packCandidate (c : Candidates b) : Address b :=
  BitVec.ofFin (Fin.castLE (fieldCount_le b) (fieldRank b (fields c)))

def readCandidate (a : Address b) : Option (Candidates b) :=
  if h : a.toFin.val < fieldCount b then
    unpack ((fieldRank b).symm ⟨a.toFin.val,h⟩)
  else none

theorem read_pack (c : Candidates b) : readCandidate (packCandidate c) = some c := by
  change (if h : (fieldRank b (fields c)).val < fieldCount b then
    unpack ((fieldRank b).symm ⟨(fieldRank b (fields c)).val,h⟩) else none) = _
  rw [dite_eq_left (fieldRank b (fields c)).isLt]
  simp only [Fin.eta,Equiv.symm_apply_apply,unpack_fields]

theorem pack_injective : Function.Injective (@packCandidate b) :=
  fun x y eq => Option.some.inj ((read_pack x).symm.trans ((congrArg readCandidate eq).trans
    (read_pack y)))

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.rowRank
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.radix_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.fieldCount_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.unpack_fields
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.read_pack
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.pack_injective
