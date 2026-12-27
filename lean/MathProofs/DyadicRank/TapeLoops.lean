import MathProofs.DyadicRank.TapeFrames

/-! Both passes use the same bounded cursor. Forward steps follow the
instruction list. The reverse pass takes its address and stop bit from
one decrement. Its structural fuel can be any strict upper bound. -/
noncomputable section
namespace DyadicRank.Tape.Ram
open Arena Cache.Slots Cache.Slots.Deferred Radix.PrimeTape
variable {I : Type} [Fintype I] {b q L : ℕ}

structure Top (I : Type) [Fintype I] (b L : ℕ) where
  file : Array (Word b)
  frames : Store I b
  pos : Word L
  fee : ℕ

def fill (q a : ℕ) : Code I → Array (Word b) → Store I b → Word L → Top I b L
  | [], r, m, i => ⟨r,m,i,1⟩
  | (j,g)::ps, r, m, i =>
    let y := execute q r j g
    let d := advance L i.val 1
    let z := fill q a ps (set r j y.1.1) (m.setIfInBounds i.val (encodeFrame y.2)) d.1
    {z with fee := z.fee + (y.1.2 + (3*transfer a b + framePort b a L + d.2 + 1))}

def drain (q a : ℕ) (m : Store I b) : ℕ → Word L → Array (Word b) → Array (Word b) × ℕ
  | 0, _, r => (r,0)
  | fuel+1, i, r =>
    let d := retreat i
    match d.1 with
    | none => (r,d.2+1)
    | some j =>
      match fetchFrame m j.val with
      | none => (r,d.2+1)
      | some e =>
        let y := pop q r (expand e)
        let z := drain q a m fuel j y.1
        (z.1,z.2 + (y.2 + (6*transfer a b + framePort b a L + d.2 + 1)))

variable [DecidableEq I] [NeZero q]

theorem fill_spec (hq : q ≤ 2^b) (a : ℕ) (ps : Code I)
    {r : Array (Word b)} {x : I → ZMod q} (hr : Matches r x)
    {m : Store I b} {t : List (Frame I (ZMod q))} (hm : Covers m t)
    (i : Word L) (hi : i.val = t.length) (hc : i.val+ps.length ≤ m.size)
    (hs : m.size < 2^L) :
    let z := fill q a ps r m i
    let u := forward ps x t
    Matches z.file u.1 ∧ Covers z.frames u.2 ∧ z.frames.size = m.size ∧
      z.pos.val = u.2.length ∧ z.fee ≤ ps.length * upRate b a L + 1 := by
  induction ps generalizing r x m t i with
  | nil => exact ⟨hr,hm,rfl,hi,by simp [fill]⟩
  | cons head ps ih =>
    obtain ⟨j,g⟩ := head
    rw [List.length_cons] at hc
    have hd := advance_spec (L := L) (x := i.val) (y := 1) (by omega)
    obtain ⟨hv,hy,he⟩ := execute_spec hr hq j g
    have hpush := hm.push (by omega) (save x j g)
    rw [← hi,← he] at hpush
    have hw := hr.set hq j (eval g x)
    rw [← hv] at hw
    have hi' : (advance L i.val 1).1.val = (save x j g :: t).length := by
      rw [hd.2,hi,List.length_cons]
    obtain ⟨hu,ht,hsize,hpos,hfee⟩ := ih hw hpush _ hi'
      (by rw [Array.size_setIfInBounds,hd.2]; omega)
      (by rw [Array.size_setIfInBounds]; exact hs)
    rw [Array.size_setIfInBounds] at hsize
    simp only [fill,forward,List.length_cons]
    refine ⟨hu,ht,hsize,hpos,?_⟩
    have hd' : (advance L i.val 1).2 = L := congrArg Prod.snd hd.1
    rw [hd',Nat.succ_mul ps.length (upRate b a L),Nat.add_right_comm _ (upRate b a L)]
    exact Nat.add_le_add hfee (Nat.add_le_add_right hy _)

theorem drain_spec (hq : q ≤ 2^b) (a : ℕ) {m : Store I b}
    (t : List (Frame I (ZMod q))) (hm : Covers m t)
    (fuel : ℕ) (hf : t.length < fuel) (i : Word L) (hi : i.val = t.length)
    {r : Array (Word b)} {u : I → ZMod q} (hr : Matches r u) (c : ℕ) :
    let z := drain q a m fuel i r
    Matches z.1 (backward t (u,c)).1 ∧ z.2 ≤ t.length * downRate b a L + (L+1) := by
  induction t generalizing fuel i r u c with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [drain,retreat_zero i hi,List.length_nil,zero_mul,zero_add,backward]
      exact ⟨hr,le_rfl⟩
  | cons e t ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [Covers] at hm
      rw [List.length_cons] at hi hf
      have hl : t.length < 2^L := by have := i.isLt; omega
      obtain ⟨hv,hc⟩ := pop_spec hr hq e
      obtain ⟨hx,hy⟩ := ih hm.2 fuel (by omega) (narrow L t.length)
        (narrow_ok _ _ hl) hv (c+(restore u e).2)
      simp only [drain,retreat_succ i t.length hi,narrow_ok L _ hl,fetchFrame_eq hm.1,
        expand_trim hq,backward,List.length_cons]
      refine ⟨hx,?_⟩
      rw [Nat.succ_mul t.length (downRate b a L),Nat.add_right_comm _ (downRate b a L)]
      exact Nat.add_le_add hy (Nat.add_le_add_right hc _)

end DyadicRank.Tape.Ram
