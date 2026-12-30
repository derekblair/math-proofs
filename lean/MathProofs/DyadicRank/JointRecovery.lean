import MathProofs.DyadicRank.JointRadix
import MathProofs.DyadicRank.JointWires

/-! Decode all coordinates with one signed radius. The projection of
each partial frame has the same value and arithmetic columns as the
corresponding scalar CRT, including its share of the common arithmetic. -/
noncomputable section
namespace DyadicRank.Radix.Joint
open Arena (Word)
variable {I W : Type} {b k B H C t : ℕ} {qs : List ℕ} {w : W}
  {ok : W → Prop} {f : Feed I W} {z : I → ℤ}

theorem scan_width (hw : ok w) (hc : qs.Pairwise Nat.Coprime) (hk : qs.prod < 2^k)
    (hB : B < 2^k)
    (hf : ∀ q ∈ qs, q.Prime ∧ q ≤ 2^b ∧ ∀ hp : Nat.Prime q, Good ok f z H C ⟨q,hp⟩) :
    let s := scan b k B f w qs
    ok s.work ∧ s.modulus < 2^k ∧
      ∀ i, (s.slots i).value < s.modulus ∧
        Valid b k B (fun q => (z i : ZMod q)) qs (view s i) := by
  obtain ⟨ho,_,hm,_,hi⟩ := scan_spec B hw qs hk hB hc hf
  refine ⟨ho,hm.trans_lt hk,fun i => ?_⟩
  have hv : Valid b k B (fun q => (z i : ZMod q)) qs (view (scan b k B f w qs) i) := by
    rw [(hi i).1]
    exact accumulate_spec _ _ _ _ _ _ hc
      (fun q h => ⟨(hf q h).1,(hf q h).2.1,rfl⟩) hB hk
  exact ⟨hv.lt,hv⟩

/-- At the cut just before q, the multiplier port receives the full
old modulus. Both reduced inputs come from the same suffix. -/
theorem round_lines {q : ℕ} [Fact q.Prime] (s : ℕ) (hw : ok w)
    (hc : (q::qs).Pairwise Nat.Coprime) (hk : qs.prod < 2^k) (hB : B < 2^k)
    (hb : q ≤ 2^b)
    (hf : ∀ p ∈ qs, p.Prime ∧ p ≤ 2^b ∧ ∀ hp : Nat.Prime p, Good ok f z H C ⟨p,hp⟩) :
    let m := (scan b k B f w qs).modulus
    distribute b k s m q (seed b k B m q) =
      (fun _ => (qs.prod.testBit,q.testBit,(B : ZMod q).val.testBit,
        ((qs.prod : ZMod q)⁻¹).val.testBit),busWidth b k * (s-1)) := by
  obtain ⟨hu,ht⟩ := List.pairwise_cons.mp hc
  have hm := (scan_spec B hw qs hk hB ht hf).2.2.1
  dsimp only
  rw [hm]
  have hq : q.Coprime qs.prod := by
    rw [Nat.coprime_list_prod_right_iff]
    exact hu
  exact distribute_spec b k s B qs.prod hb hB hk hq

open PrimeTape.Shift in
theorem restart (k B : ℕ) (f : Feed I W) (w : W) (hp : ∀ q ∈ qs, q.Prime)
    (hb : ∀ q ∈ qs, q ≤ 2^b) (i : ℕ) (hi : i ≤ qs.length)
    (g : ReadyBank b 0 (atPrefix b (b*qs.length) qs i)) :
    drive b (update b k B f) (atPrefix b (b*qs.length) qs i)
      (scan b k B f w (qs.drop i)) g = scan b k B f w qs := by
  rw [drive_prefix _ hp hb i hi (Nat.mul_le_mul_left b hi) _ rfl]
  unfold scan
  rw [← List.foldr_append,List.take_append_drop]

theorem cut_width (hw : ok w) (hc : qs.Pairwise Nat.Coprime)
    (hk : b*qs.length+1 ≤ k) (hB : B < 2^k)
    (hf : ∀ q ∈ qs, q.Prime ∧ q ≤ 2^b ∧ ∀ hp : Nat.Prime q, Good ok f z H C ⟨q,hp⟩)
    (j : ℕ) :
    let s := scan b k B f w (qs.drop j)
    ok s.work ∧ s.modulus < 2^k ∧
      ∀ i, (s.slots i).value < s.modulus ∧
        Valid b k B (fun q => (z i : ZMod q)) (qs.drop j) (view s i) := by
  have hm (q : ℕ) (h : q ∈ qs.drop j) := hf q (List.mem_of_mem_drop h)
  have hl : (qs.drop j).length ≤ qs.length := by rw [List.length_drop]; exact Nat.sub_le _ _
  have ht := PrimeTape.product_bits (qs.drop j) (fun q h => (hm q h).2.1)
  exact scan_width hw (hc.sublist (List.drop_sublist _ _))
    (ht.trans_le (Nat.pow_le_pow_right (by decide)
      ((Nat.succ_le_succ (Nat.mul_le_mul_left b hl)).trans hk))) hB hm

def decode (k B : ℕ) (s : Frame I W) (i : I) :=
  let r := Wide.finish k B (s.slots i).value
  (r.1,(s.slots i).columns+r.2)

theorem decode_spec (s : Frame I W) (i : I) (u : ℤ) (hu : |u| ≤ (B : ℤ))
    (hc : qs.Pairwise Nat.Coprime) (hs : 2*B < qs.prod) (hk : qs.prod < 2^k)
    (hp : ∀ q ∈ qs, q.Prime) (hb : ∀ q ∈ qs, q ≤ 2^b)
    (hm : s.common = qs.length*commonFee b k)
    (hv : view s i = accumulate b k B (residue u) qs) :
    decode k B s i = (u,qs.length*valueFee b k+k) := by
  have hr := recover_spec b k B (fun q => (u : ZMod q)) (residue u) qs hc
    (fun q h => ⟨hp q h,hb q h,rfl⟩) hs hk
  rw [signedCRT_exact _ _ (fun q h => (hp q h).ne_zero) _ hs _ u hu (fun _ _ => rfl),
    recover,← hv] at hr
  have he : (decode k B s i).2 + s.common = qs.length*Radix.fee b k+k := by
    rw [← show (view s i).columns + (Wide.finish k B (view s i).value).2 =
      qs.length*Radix.fee b k+k from congrArg Prod.snd hr]
    exact Nat.add_right_comm _ _ _
  rw [hm,split_fee,Nat.mul_add,Nat.add_right_comm (qs.length*valueFee b k)] at he
  have hu := congrArg Prod.fst hr
  exact Prod.ext hu (Nat.add_right_cancel he)

variable [Fintype I]

def close (k B : ℕ) (s : Frame I W) : (I → ℤ) × ℕ :=
  let d := decode k B s
  (fun i => (d i).1,s.openings+s.common+∑ i, ((s.slots i).queries+(d i).2))

def delivery (b k t s : ℕ) :=
  transport b k t s + t*(busWidth b k * (s-1))

def limit (b k t H C s : ℕ) :=
  t*H + t*commonFee b k + s*(t*C+(t*valueFee b k+k)) + delivery b k t s

def run (k B : ℕ) (f : Feed I W) (w : W) (h : ∀ q ∈ qs, q.Prime)
    (hb : ∀ q ∈ qs, q ≤ 2^b) (ht : qs.length = t) (old : Word (b*t)) :=
  let s := sweep (update b k B f) (start I w) h hb ht old
  let a := close k B s
  (a.1,a.2+delivery b k t (Fintype.card I))

theorem run_spec (hw : ok w) (hz : ∀ i, |z i| ≤ (B : ℤ))
    (hc : qs.Pairwise Nat.Coprime) (hs : 2*B < qs.prod) (hk : qs.prod < 2^k)
    (h : ∀ q ∈ qs, q.Prime) (hb : ∀ q ∈ qs, q ≤ 2^b) (ht : qs.length = t)
    (hf : ∀ q ∈ qs, ∀ hp : Nat.Prime q, Good ok f z H C ⟨q,hp⟩)
    (old : Word (b*t)) :
    let a := run k B f w h hb ht old
    a.1 = z ∧ a.2 ≤ limit b k t H C (Fintype.card I) := by
  subst t
  let s := scan b k B f w qs
  obtain ⟨_,ha,_,hm,hi⟩ := scan_spec (b := b) (f := f) (z := z) (H := H) (C := C)
    B hw qs hk (by omega) hc (fun q hq => ⟨h q hq,hb q hq,hf q hq⟩)
  have hd (i : I) := decode_spec s i (z i) (hz i) hc hs hk h hb hm (hi i).1
  have he := sweep_eq (update b k B f) (start I w) h hb rfl old
  simp only [run,he,close,limit]
  refine ⟨funext (fun i => congrArg Prod.fst (hd i)),Nat.add_le_add_right ?_ _⟩
  refine Nat.add_le_add (Nat.add_le_add ha hm.le) ?_
  calc
    _ ≤ ∑ _i : I, (qs.length*C+(qs.length*valueFee b k+k)) :=
      Finset.sum_le_sum fun i _ => Nat.add_le_add (hi i).2 (congrArg Prod.snd (hd i)).le
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul]

/-- Savings at a fixed common upper bound for each opening and
coordinate. Preparation and screening are accounted for separately. -/
theorem limit_saving (b k t H C s : ℕ) (hk : 2*b+1 ≤ k) :
    (s+1)*(t*(H+C)+(t*Radix.fee b k+k)+PrimeTape.Shift.units b k t) =
      limit b k t H C (s+1) +
        s*(t*H + t*netFee b k + PrimeTape.Shift.units b 0 t + k + t*(2*k)) := by
  rw [split_fee,Nat.mul_add (s+1) _ (PrimeTape.Shift.units b k t),transport_saving]
  unfold limit delivery
  rw [(netFee_spec b k hk).1,Nat.add_sub_cancel]
  ring

end DyadicRank.Radix.Joint
