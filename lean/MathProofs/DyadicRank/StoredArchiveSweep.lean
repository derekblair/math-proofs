import MathProofs.DyadicRank.StoredArchiveCall

/-! Accumulate a single packed tape above the shared call window.
A later call reuses scratch without overwriting any saved packet. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Lookup (Packed)
open Emit (Sent)

def run (p : Plan) (q h : ℕ) : List Job → ℕ → Bank → Sent
  | [], _, b => ⟨0,b,0⟩
  | j :: js, s, b =>
    let z := issue p q h j b
    let u := save j.size (locate p z) s z.2.2.2.1
    let v := run p q h js (s+p.w*u.count) u.bank
    Emit.extra z.2.2.2.2 (Emit.combine u v)

def space (r : ℕ) (N : Rows) (js : List Job) := (js.map fun j => j.allow r N).sum

def price (q w h : ℕ) (N : Rows) (js : List Job) := (js.map fun j => j.price q w h N).sum

structure Output (p : Plan) (q : ℕ) [Fact q.Prime] (N : Rows) (js : List Job)
    (s : ℕ) (b : Bank) (z : Sent) : Prop where
  window : Window p.raw (s+p.w*z.count) b z.bank
  keep : ∀ a xs, p.top ≤ a → Packed a p.w b xs → a+p.w*xs.length ≤ s → Packed a p.w z.bank xs
  tape : ∃ xs, Tape q p.n p.w N js xs ∧ z.count = xs.length ∧ Packed s p.w z.bank xs

variable {p : Plan} {q h r s : ℕ} [Fact q.Prime] {N : Rows} {j : Job} {js : List Job} {b : Bank}

structure Done (p : Plan) (q h r : ℕ) [Fact q.Prime] (N : Rows) (js : List Job)
    (s : ℕ) (b : Bank) (z : Sent) : Prop extends Output p q N js s b z where
  count : z.count ≤ space r N js
  cost : z.probes ≤ price q p.w h N js + 2*p.w*space r N js

set_option maxHeartbeats 2000000 in
theorem run_spec (f : Fits p q) (u : Ready p N b) (hs : p.top ≤ s)
    (ha : ∀ j ∈ js, Safe p.n q h r N j) (hr : s+p.w*space r N js ≤ b.size) :
    Done p q h r N js s b (run p q h js s b) := by
  induction js generalizing s b with
  | nil =>
    exact ⟨⟨Window.refl ..,fun _ _ _ hp _ => hp,⟨[],.nil,rfl,by simp [Packed]⟩⟩,le_rfl,Nat.zero_le _⟩
  | cons j js ih =>
    let z := issue p q h j b
    let l := locate p z
    let t := save j.size l s z.2.2.2.1
    let xs := packet j.size l z.2.2.2.1
    have he : space r N (j :: js) = j.allow r N + space r N js := by simp [space]
    have hp : price q p.w h N (j :: js) = j.price q p.w h N + price q p.w h N js := by simp [price]
    rw [he,Nat.mul_add] at hr
    have hz : Result p q h r N j b z :=
      issue_spec f u (ha j List.mem_cons_self) (by omega)
    have h₁ : p.w*(2+l.m+l.a*j.size) ≤ p.w*j.allow r N := Nat.mul_le_mul_left _ hz.space
    have ht : Emit.Produced s p.w z.2.2.2.1 (l.m+l.a*j.size) xs t :=
      save_spec (hz.rank.trans_lt f.count) (hz.hits.trans_lt f.hits) (hz.endPos.trans hs)
        (by change s+p.w*(2+l.m+l.a*j.size) ≤ z.2.2.2.1.size; rw [hz.window.size]; omega)
    have hc : t.count ≤ j.allow r N := ht.count.trans_le ((packet_length ..).trans_le hz.space)
    have ht' := Nat.mul_le_mul_left p.w hc
    have hd := p.raw_le.trans (p.dir_le.trans hs)
    have hw : Window p.raw (s+p.w*t.count) b t.bank :=
      (hz.window.widen le_rfl (hs.trans (Nat.le_add_right ..))).trans
        (ht.window.widen hd (by rw [ht.count]))
    have hv := ih (s := s+p.w*t.count) (u.keep hw) (hs.trans (Nat.le_add_right ..))
      (fun a h => ha a (List.mem_cons_of_mem j h)) (by rw [hw.size]; omega)
    let v := run p q h js (s+p.w*t.count) t.bank
    rw [run]
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · change Window p.raw (s+p.w*(t.count+v.count)) b v.bank
      rw [Nat.mul_add,← Nat.add_assoc]
      exact (hw.widen le_rfl (Nat.le_add_right ..)).trans hv.window
    · intro a ws hat hws he'
      exact hv.keep a ws hat ((hws.keep hz.window (.inr hat)).keep ht.window (.inl he'))
        (he'.trans (Nat.le_add_right ..))
    · obtain ⟨ys,hy,hc',hy'⟩ := hv.tape
      have hx := hv.keep
      refine ⟨xs ++ ys,.cons hz.correct hy,?_,Emit.packed_append.mpr ⟨?_,?_⟩⟩
      · rw [List.length_append]
        exact congrArg₂ (· + ·) ht.count hc'
      · exact hx s xs hs ht.packed (by rw [ht.count])
      · rw [← ht.count]; exact hy'
    · rw [he]
      exact Nat.add_le_add hc hv.count
    · have htfee : t.probes ≤ 2*p.w*j.allow r N := by
        rw [ht.probes, Nat.mul_comm 2 p.w, Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (by
          have hx : xs.length = 2+l.m+l.a*j.size := packet_length ..
          have hy : 2+l.m+l.a*j.size ≤ j.allow r N := hz.space
          omega)
      rw [he,hp,Nat.mul_add]
      exact (Nat.add_le_add hz.probes (Nat.add_le_add htfee hv.cost)).trans_eq (by ac_rfl)

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
