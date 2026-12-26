import MathProofs.DyadicRank.PrimeResume

/-! Bounds before narrowing the results of a live update, and the
part of the prime transport charge still due at a restart. -/
noncomputable section
namespace DyadicRank.Radix.PrimeTape
open Arena Cache.Slots.Deferred
variable {W : Type} {b k B t q : ℕ}

/-- The wide addend, the sum and the new modulus are bounded at the
outputs of the arithmetic primitives, before writing the registers. -/
def FitsProducts (b k B m x q y : ℕ) : Prop :=
  let d := digit b k B m x q y
  let a := Wide.multiply k m b d.1
  let r := Bits.adc k x a.1 0
  let n := Wide.multiply k m (b+1) q
  d.1 < q ∧ a.1 < 2^k ∧ r.1 < n.1 ∧ n.1 < 2^k ∧
    d.2 + a.2 + r.2 + n.2 = Radix.fee b k

theorem products_fit [hq : Fact q.Prime] (m x : ℕ) (y : ZMod q)
    (h : q ≤ 2^b) (hB : B < 2^k) (hm : m*q < 2^k) (hx : x < m) (hc : q.Coprime m) :
    FitsProducts b k B m x q y.val := by
  let d := (correction B m x y).val
  have hd : d < q := (correction B m x y).val_lt
  have hw := (Nat.le_mul_of_pos_right m hq.out.pos).trans_lt hm
  have ha : m*d < 2^k := (Nat.mul_le_mul_left m hd.le).trans_lt hm
  have hs : x + m*d < m*q := by
    have hl := Nat.mul_le_mul_left m (show d+1 ≤ q from hd)
    rw [Nat.mul_succ] at hl
    omega
  have hp : q < 2^(b+1) := by rw [pow_succ]; have := hq.out.pos; omega
  simp only [FitsProducts,digit_spec b k B m x y h hB hw hx hc,
    Wide.multiply_spec k m b (correction B m x y).val hw (hd.trans_le h) ha,
    Bits.adc_spec k x (m*(correction B m x y).val) 0 (hx.trans hw) ha (by decide),Nat.add_zero,
    Wide.multiply_spec k m (b+1) q hw hp hm]
  exact ⟨hd,ha,hs,hm,rfl⟩

set_option maxHeartbeats 800000 in
/-- At a genuine read both products fit by the bounds for the two
adjacent suffixes. The query runs on the actual incoming workspace. -/
theorem products_liveAt {f : WorkingOracle W} {u : Oracle} {ok : W → Prop}
    (hf : Refines ok f u) {w : W} (hw : ok w)
    (qs : List ℕ) (h : ∀ q ∈ qs, q.Prime) (ht : qs.length = t)
    (co : qs.Pairwise Nat.Coprime) (hb : ∀ q ∈ qs, q ≤ 2^b)
    (hk : b*t+1 ≤ k) (hB : B < 2^k) (z : ℤ)
    (hu : ∀ q ∈ qs, ∀ hp : Nat.Prime q, (u q hp).1 = (z : ZMod q).val)
    (i : ℕ) (hi : i < t) :
    let s := liveAt b k B t f w qs h (i+1)
    let p := fetch (pack b t qs h).data i
    let y := unpriced f p.val p.property s.work
    FitsProducts b k B s.modulus.val s.value.val p.val y.1 := by
  let p := fetch (pack b t qs h).data i
  have hj : i < qs.length := hi.trans_eq ht.symm
  have ep : p.val = qs[i] := (fetch_eq (pack_spec b qs h ht.le).1 i hj).2
  have hp : p.val ∈ qs := by rw [ep]; exact List.getElem_mem hj
  have he : qs.drop i = p.val :: qs.drop (i+1) := by rw [ep,List.drop_eq_getElem_cons hj]
  have hco : (qs.drop i).Pairwise Nat.Coprime := co.sublist (List.drop_sublist _ _)
  rw [he] at hco
  have hc : p.val.Coprime (qs.drop (i+1)).prod := by
    rw [Nat.coprime_list_prod_right_iff]
    exact (List.pairwise_cons.mp hco).1
  have hr := registers hf hw qs h ht co hb hk hB z hu
  obtain ⟨ha,hv,hm,hw'⟩ := hr (i+1) hi
  obtain ⟨_,hv',hm',hw''⟩ := hr i hi.le
  let a := (atCut b k B t f w qs h (i+1)).1
  have hv0 : a.1.1.modulus = (qs.drop (i+1)).prod := hv.prod
  have hm0 : a.1.1.modulus < 2^k := hm.trans_le hw'
  have hm1 : a.1.1.modulus * p.val < 2^k := by
    rw [hv0,Nat.mul_comm,← List.prod_cons,← he,← hv'.prod]
    exact hm'.trans_le hw''
  have hc0 : p.val.Coprime a.1.1.modulus := by rw [hv0]; exact hc
  have hy : (unpriced f p.val p.property a.2).1 = (z : ZMod p.val).val :=
    (congrArg Prod.fst (hf p.val p.property a.2 ha).1).trans (hu _ hp p.property)
  letI : Fact p.val.Prime := ⟨p.property⟩
  change FitsProducts b k B (narrow k a.1.1.modulus).val (narrow k a.1.1.value).val
    p.val (unpriced f p.val p.property a.2).1
  rw [narrow_ok _ _ hm0,narrow_ok _ _ (hv.lt.trans hm0),hy]
  exact products_fit _ _ (z : ZMod p.val) (hb _ hp) hB hm1 hv.lt hc0

/-- With the array retained, the only transport left is one read
per remaining entry and the zero test. The writer is already paid. -/
theorem remaining_fee (b k B : ℕ) (f : WorkingOracle W) (w : W)
    (qs : List ℕ) (h : ∀ q ∈ qs, q.Prime) (ht : qs.length = t) (i : ℕ) (hi : i ≤ t) :
    (atCut b k B t f w qs h i).2 + i*readRate b (cursorWidth t) + (cursorWidth t+1) =
      fee b t := by
  have hs : (t-i)*readRate b (cursorWidth t) + i*readRate b (cursorWidth t) =
      t*readRate b (cursorWidth t) := by rw [← Nat.add_mul,Nat.sub_add_cancel hi]
  simp only [atCut_eq b k B t f w qs h ht i hi,fee]
  rw [Nat.add_assoc (t*writeRate b (cursorWidth t)+1) _ (i*readRate b (cursorWidth t)),hs]

end DyadicRank.Radix.PrimeTape
