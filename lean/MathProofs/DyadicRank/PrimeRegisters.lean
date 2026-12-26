import MathProofs.DyadicRank.PrimeLoop

/-! Inspect a running prime loop immediately after the suffix starting
at index i. No final reconstruction hypothesis is needed about that
suffix. In particular, its product may be smaller than the radius. -/
noncomputable section
namespace DyadicRank.Radix.PrimeTape
open Arena Cache.Slots.Deferred
variable {W : Type} {b k B t : ℕ}

def atCut (b k B t : ℕ) (f : WorkingOracle W) (w : W)
    (qs : List ℕ) (h : ∀ q ∈ qs, q.Prime) (i : ℕ) :=
  let v := pack b t qs h
  drain b k B f v.data (t-i) v.pos (initial w) v.cost

theorem atCut_eq (b k B t : ℕ) (f : WorkingOracle W) (w : W)
    (qs : List ℕ) (h : ∀ q ∈ qs, q.Prime) (ht : qs.length = t) (i : ℕ) (hi : i ≤ t) :
    atCut b k B t f w qs h i =
      (consumeWith b k B f w (qs.drop i) (fun p hp => h p (List.mem_of_mem_drop hp)),
        t*writeRate b (cursorWidth t)+1+(t-i)*readRate b (cursorWidth t)) := by
  let v := pack b t qs h
  obtain ⟨hd,_,hp,hc⟩ := pack_spec b qs h ht.le
  have hl : (qs.drop i).length = t-i := by rw [List.length_drop,ht]
  have hs : v.pos.val = i+(qs.drop i).length := by
    rw [hl,Nat.add_sub_of_le hi]
    exact hp.trans ht
  have hr : ∀ j (hj : j < (qs.drop i).length), (fetch v.data (i+j)).val = (qs.drop i)[j] := by
    intro j hj
    have hu : i+j < qs.length := by rw [hl] at hj; omega
    rw [List.getElem_drop]
    exact (fetch_eq hd _ hu).2
  have e := drain_split b k B f v.data w v.cost (qs.drop i)
    (fun p hq => h p (List.mem_of_mem_drop hq)) i 0 v.pos hs hr
  simpa only [atCut,v,drain,hl,hc,ht,Nat.add_zero] using e

/-- The extra bit includes a product exactly equal to the power of two. -/
theorem product_bits (qs : List ℕ) (hb : ∀ q ∈ qs, q ≤ 2^b) :
    qs.prod < 2^(b*qs.length+1) := by
  have hu := product_fits b qs hb
  have : 0 < 2^(b*qs.length) := by positivity
  rw [pow_succ]
  omega

/-- The arithmetic and workspace invariants hold at each stopping
point, including the empty suffix and the point before the exit test. -/
theorem registers {f : WorkingOracle W} {u : Oracle} {ok : W → Prop}
    (hf : Refines ok f u) {w : W} (hw : ok w)
    (qs : List ℕ) (h : ∀ q ∈ qs, q.Prime) (ht : qs.length = t)
    (co : qs.Pairwise Nat.Coprime) (hb : ∀ q ∈ qs, q ≤ 2^b)
    (hk : b*t+1 ≤ k) (hB : B < 2^k) (z : ℤ)
    (hu : ∀ q ∈ qs, ∀ hp : Nat.Prime q, (u q hp).1 = (z : ZMod q).val)
    (i : ℕ) (hi : i ≤ t) :
    let a := (atCut b k B t f w qs h i).1
    let s := a.1.1
    ok a.2 ∧ Valid b k B (fun q => (z : ZMod q)) (qs.drop i) s ∧
      s.modulus < 2^(b*(t-i)+1) ∧ 2^(b*(t-i)+1) ≤ 2^k := by
  let xs := qs.drop i
  have hm : ∀ q ∈ xs, q ∈ qs := fun _ hq => List.mem_of_mem_drop hq
  have hp : ∀ q ∈ xs, q.Prime := fun q hq => h q (hm q hq)
  have hc : xs.Pairwise Nat.Coprime := co.sublist (List.drop_sublist _ _)
  have hl : xs.length = t-i := by simp only [xs,List.length_drop,ht]
  have hd : xs.prod < 2^(b*(t-i)+1) := by
    rw [← hl]
    exact product_bits xs (fun q hq => hb q (hm q hq))
  have he : 2^(b*(t-i)+1) ≤ 2^k := Nat.pow_le_pow_right (by decide)
    ((Nat.succ_le_succ (Nat.mul_le_mul_left b (Nat.sub_le t i))).trans hk)
  let y := fun q : ℕ => if hq : q.Prime then u q hq else (0,0)
  have hy (q : ℕ) (hq : q.Prime) : u q hq = y q := by simp [y,hq]
  have hv (q : ℕ) (hq : q ∈ xs) :
      q.Prime ∧ q ≤ 2^b ∧ (y q).1 = (z : ZMod q).val :=
    ⟨hp q hq,hb q (hm q hq),(congrArg Prod.fst (hy q (hp q hq))).symm.trans
      (hu q (hm q hq) (hp q hq))⟩
  have hr := accumulate_spec b k B (fun q => (z : ZMod q)) (fun q => (y q).1)
    xs hc hv hB (hd.trans_le he)
  obtain ⟨es,ho⟩ := consumeWith_spec b k B hf hw xs hp
  have ea := es.trans ((consume_eq b k B u y hy xs hp).trans (stream_eq b k B y xs))
  dsimp only
  rw [atCut_eq b k B t f w qs h ht i hi]
  refine ⟨ho,?_⟩
  change Valid _ _ _ _ _ (consumeWith b k B f w xs hp).1.1 ∧
    (consumeWith b k B f w xs hp).1.1.modulus < _ ∧ _
  rw [ea]
  exact ⟨hr,hr.prod.trans_lt hd,he⟩

end DyadicRank.Radix.PrimeTape
