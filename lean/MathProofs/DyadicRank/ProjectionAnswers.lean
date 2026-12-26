import MathProofs.DyadicRank.ProjectionRead

/-! Compact the completed interval into fixed-width words. The source
and destination have identical indices and independent address spaces.
One cursor serves both. The reader closes over only the new array. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse
open Shared.Ram (Mem)

variable {B L n r q b : ℕ} {a : Mem}

def answerWord (w : Words B) (i : ℕ) := (w[i]?.getD (narrow B 0)).val

def Copied (a : Mem) (w : Words B) : Prop :=
  ∀ j < w.size, answerWord w j = rawWord a j

theorem Copied.push {w : Words B} (h : Copied a w) (hx : rawWord a w.size < 2^B) :
    Copied a (w.push (narrow B (rawWord a w.size))) := by
  intro j hj
  rw [Array.size_push] at hj
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hlt
  · simp [answerWord,Array.getElem?_push,narrow_ok _ _ hx]
  · have he := h j hlt
    unfold answerWord at he ⊢
    simpa [Array.getElem?_push,hlt.ne] using he

def answerRate (B α L : ℕ) := 2*transfer α B + L + L + 1

def answerFee (B α L m : ℕ) := m*answerRate B α L + (L+1)

/-- The terminal comparison also runs on an empty tape. Fuel is a
totality bound. On valid inputs the comparison ends the loop. -/
def answerLoop (B α : ℕ) (a : Mem) (m : Word L) : ℕ → Tape B L → Tape B L
  | 0, t => t
  | fuel+1, t =>
    let c := before t.pos m
    if c.1 then
      let i := t.pos.val
      let x := narrow B (rawWord a i)
      let u := advance L i 1
      answerLoop B α a m fuel
        ⟨t.data.push x,u.1,t.cost+(2*transfer α B+c.2+u.2+1)⟩
    else ⟨t.data,t.pos,t.cost+(c.2+1)⟩

theorem answerLoop_spec (α : ℕ) (m : Word L) (fuel : ℕ) (t : Tape B L)
    (hs : t.data.size = t.pos.val) (hi : t.pos.val ≤ m.val)
    (hf : m.val-t.pos.val < fuel) (hc : Copied a t.data)
    (hw : ∀ j < m.val, rawWord a j < 2^B) :
    let u := answerLoop B α a m fuel t
    u.data.size = m.val ∧ u.pos.val = m.val ∧ Copied a u.data ∧
      u.cost = t.cost + (m.val-t.pos.val)*answerRate B α L + (L+1) := by
  induction fuel generalizing t with
  | zero => omega
  | succ fuel ih =>
    simp only [answerLoop,before_spec,decide_eq_true_eq]
    by_cases h : t.pos.val < m.val
    · rw [ite_eq_left h]
      have ha := advance_spec (L := L) (x := t.pos.val) (y := 1)
        (show t.pos.val+1 < 2^L from lt_of_le_of_lt h m.isLt)
      let v : Tape B L :=
        ⟨t.data.push (narrow B (rawWord a t.pos.val)),(advance L t.pos.val 1).1,
          t.cost+(2*transfer α B+L+(advance L t.pos.val 1).2+1)⟩
      have hv : v.pos.val = t.pos.val+1 := ha.2
      have hv' : v.data.size = v.pos.val := by
        rw [hv]
        simp only [v,Array.size_push,hs]
      have hp : Copied a v.data := by
        have he := hc.push (hw _ (hs.trans_lt h))
        rw [hs] at he
        exact he
      obtain ⟨hd,he,hr,hcost⟩ := ih v hv' (by omega) (by omega) hp
      refine ⟨hd,he,hr,hcost.trans ?_⟩
      have how : m.val-t.pos.val = m.val-(t.pos.val+1)+1 := by omega
      rw [hv,how,Nat.succ_mul]
      simp only [v,ha.1,answerRate]
      omega
    · rw [ite_eq_right h]
      have he : t.pos.val = m.val := by omega
      exact ⟨hs.trans he,he,hc,by simp [he]⟩

def packAnswers (B α L len : ℕ) (a : Mem) :=
  let t : Tape B L := ⟨Array.emptyWithCapacity len,narrow L 0,0⟩
  let u := answerLoop B α a (narrow L len) (len+1) t
  (u.data,u.cost)

theorem packAnswers_spec (α : ℕ) {len : ℕ} (hl : len < 2^L)
    (hw : ∀ j < len, rawWord a j < 2^B) :
    let u := packAnswers B α L len a
    u.1.size = len ∧ Copied a u.1 ∧ u.2 = answerFee B α L len := by
  let t : Tape B L := ⟨Array.emptyWithCapacity len,narrow L 0,0⟩
  have hz : t.pos.val = 0 := narrow_ok L 0 (by positivity)
  have he : t.data.size = 0 := by simp [t]
  have hm := narrow_ok L len hl
  have hc : Copied a t.data := by intro j hj; rw [he] at hj; omega
  obtain ⟨hd,_,hr,hcost⟩ := answerLoop_spec α (narrow L len) (len+1) t
    (he.trans hz.symm) (by omega) (by omega) hc (by rw [hm]; exact hw)
  refine ⟨hd.trans hm,hr,hcost.trans ?_⟩
  rw [hz,hm,Nat.sub_zero]
  simp [t,answerFee]

variable {o : Order (Fin n)} {N : Input n} {v : Image n}

theorem answer_length (e : Ready o N v) (hr : bounded (host N) r (depth o) o.vertices)
    (α : ℕ) :
    let d := depth o
    let u := writeTape α (tapeWidth n d) d o.vertices (snapshot v.mem d o.vertices v.root)
    u.1.size ≤ d*n*r ∧ u.1.size < 2^tapeWidth n d := by
  have hs := (space e.tree hr).1
  rw [length_eq] at hs
  have hf := snapshot_fits o v e
  have he := (writeTape_spec α _ hf).1
  rw [measureCounts_spec (L := tapeWidth n (depth o))
    (snapshot v.mem (depth o) o.vertices v.root) 0 (by rw [zero_add]; exact hf),zero_add] at he
  exact ⟨he.symm.trans_le hs,he.symm.trans_lt hf⟩

/-- Only the answer interval needs a word bound. The final scratch
contents can be arbitrary. All reads used in copying are in bounds. -/
theorem directory_answers (e : Ready o N v) [Fact q.Prime] (hb : q ≤ 2^b) (α : ℕ)
    (a : Mem) :
    let d := depth o
    let B := MomentGrid.bits (side n) b
    let L := tapeWidth n d
    let u := writeTape α L d o.vertices (snapshot v.mem d o.vertices v.root)
    let p := pass (engines n B q α) B q α u.1 d o.vertices u.2.1
    let z := p.run a
    let w := packAnswers B α L u.1.size z.1
    required u.1 u.2.1 ≤ a.size →
      (∀ i < u.1.size, i < z.1.size ∧ rawWord z.1 i < q ∧ answerWord w.1 i = rawWord z.1 i) ∧
      w.1.size = u.1.size ∧ p.check (answerWord w.1) ∧
      z.2 = p.price () ∧ w.2 = answerFee B α L u.1.size := by
  intro d B L u p z w ha
  obtain ⟨hz,hw,hc,ht⟩ := (directory_pass e B q α).2 a ha
  have hB : q ≤ 2^B := hb.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hl : searchLimit (side n+18) ≤ 2^B :=
    (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hq (i : ℕ) (hi : i < u.1.size) : rawWord z.1 i < q :=
    hw i (Nat.zero_le _) hi (Fact.out : q.Prime) hB hl
  have hs : u.1.size ≤ z.1.size :=
    ((Nat.le_add_right _ _).trans ha).trans_eq hz.size.symm
  have hL : u.1.size < 2^L := (answer_length e (host_bound N _ _) α).2
  obtain ⟨hsize,hread,hfee⟩ := packAnswers_spec (a := z.1) (B := B) α hL
    (fun i hi => (hq i hi).trans_le hB)
  have he (i : ℕ) (hi : i < u.1.size) : answerWord w.1 i = rawWord z.1 i :=
    hread i (hi.trans_le hsize.ge)
  exact ⟨fun i hi => ⟨hi.trans_le hs,hq i hi,he i hi⟩,hsize,
    hc _ (fun i _ hi => he i hi),ht,hfee⟩

end DyadicRank.Cache.Slots.Deferred.Direct
