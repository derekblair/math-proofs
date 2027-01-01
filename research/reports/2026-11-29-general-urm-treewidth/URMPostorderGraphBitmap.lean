import URMPostorderGraphExtent
import URMPostorderGraphFeasible

/-!
Serialize a candidate key by its occupancy and the characteristic
word of its canonical rival directory. A common signed width works
for all offers, including those subsequently lost in competition.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Bitmap
open Profiles
variable {t p w m s : Nat}

/-- One bit for each possible rival entry. -/
def flags (xs : List (Entry t)) := (catalog t).map fun e => decide (e ∈ xs)

def select {α : Type} : List α → List Bool → List α
  | a::as,b::bs => if b then a::select as bs else select as bs
  | _,_ => []

private theorem select_map {α : Type} (xs : List α) (f : α → Bool) :
    select xs (xs.map f) = xs.filter f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,select,ih,List.filter_cons]

private theorem inverse (bs : List Bool) :
    word (BitVec.ofBoolListLE bs) = bs := by
  apply List.ext_getElem
  · exact length_word _
  intro i hi hj
  simp only [word,List.getElem_ofFn,BitVec.getLsbD_ofBoolListLE]
  simp [List.getD_eq_getElem?_getD,hj]

abbrev size (t : Nat) := t+1+cap t

def vector (xs : List (Entry t)) : BitVec (cap t) :=
  (BitVec.ofBoolListLE (flags xs)).cast (by rw [flags,List.length_map,(sizes t).2.1,cap])

def encode (x : Key t) : BitVec (size t) := Feasible.pack x.1 ++ vector x.2

def decode (x : BitVec (size t)) : Key t :=
  ((Feasible.read (x.extractLsb' (cap t) (t+1))).load,
    select (catalog t) (word (x.extractLsb' 0 (cap t))))

def Valid (x : Key t) := (∀ i, x.1 i ≤ 1) ∧ normal x.2 = x.2

theorem valid {f : Load t} (le : ∀ i, f i ≤ 1) (xs : List (Entry t)) :
    Valid (f,normal xs) := by
  refine ⟨le,?_⟩
  change normal (normal xs) = normal xs
  apply List.filter_congr
  intro x m
  exact decide_eq_decide.mpr ((normal_iff _ _).trans (and_iff_right ((catalog_iff x).mp m)))

theorem recover {x : Key t} (ok : Valid x) : decode (encode x) = x := by
  have read (xs : List (Entry t)) : word (vector xs) = flags xs := by
    have uncast {a b : Nat} (eq : a = b) (v : BitVec a) : word (v.cast eq) = word v := by
      subst b
      rfl
    rw [vector,uncast,inverse]
  rw [decode,encode,BitVec.extractLsb'_append_eq_left,BitVec.extractLsb'_append_eq_right,
    Feasible.recover ok.1,read,flags,select_map]
  exact Prod.ext rfl ok.2

def width (m w : Nat) := m.log2+1+w+1

theorem signed (z : Int) (bound : z.natAbs ≤ m*2^w) :
    (BitVec.ofInt (width m w) z).toInt = z := by
  have lt : z.natAbs < 2^(width m w - 1) := by
    rw [width,Nat.add_one_sub_one,Nat.pow_add]
    exact Nat.lt_of_le_of_lt bound
      (Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.pow_pos (by decide)))
  have e : (2 : Int)^(width m w - 1) = ↑((2 : Nat)^(width m w - 1)) := by
    rw [Int.natCast_pow]; rfl
  apply BitVec.toInt_ofInt_eq_self (w := width m w) (Nat.succ_pos _)
  all_goals rw [e]; omega

theorem amount (b : Bool) (z : BitVec (w+1)) :
    (Degree.weight b z.toInt).natAbs ≤ 2^w := by
  have l := BitVec.le_toInt z
  have u := BitVec.toInt_lt (x := z)
  have e : (2 : Int)^w = ↑((2 : Nat)^w) := by rw [Int.natCast_pow]; rfl
  rw [Nat.add_one_sub_one,e] at l u
  cases b <;> simp only [Degree.weight,ite_true,Bool.false_eq_true,ite_false] <;> omega

theorem score (f : Degree.Choice p w) (d : Script.Code p w t) :
    (value f d).natAbs ≤ (Simple.records d).length * 2^w := by
  induction d with
  | leaf => exact Nat.zero_le _
  | add _ _ _ ih | drop _ _ _ ih => exact ih
  | edge e i j d ih =>
    rw [Simple.records,List.length_append,Nat.add_mul,List.length_singleton,Nat.one_mul]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ih (amount (f e) e.2.2.2))
  | join l r il ir =>
    rw [Simple.records,List.length_append,Nat.add_mul]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add il ir)

end URMBitRun.Graph.Bitmap

#print axioms URMBitRun.Graph.Bitmap.valid
#print axioms URMBitRun.Graph.Bitmap.recover
#print axioms URMBitRun.Graph.Bitmap.signed
#print axioms URMBitRun.Graph.Bitmap.amount
#print axioms URMBitRun.Graph.Bitmap.score
