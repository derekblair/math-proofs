import MathProofs.DyadicRank.Arena

/-! Persistent dictionary updates in the shared array. A write allocates
the payload first and copies ancestors from bottom to top. All old roots
continue to denote their original dictionaries. -/
namespace DyadicRank.Arena.Heap
open Route
variable {n : ℕ} {h g u : Heap n}

structure Effect (h g : Heap n) (c : ℕ) : Prop extends Extends h g where
  good : Good g
  cost : g.ticks ≤ h.ticks+c

theorem Effect.id (a : Good h) : Effect h h 0 :=
  ⟨Extends.refl _,a,le_rfl⟩

theorem Effect.thenDo {a b : ℕ} (x : Effect h g a) (y : Effect g u b) : Effect h u (a+b) :=
  ⟨x.toExtends.trans y.toExtends,y.good,by have := x.cost; have := y.cost; omega⟩

theorem Effect.weaken {a b : ℕ} (x : Effect h g a) (he : a ≤ b) : Effect h g b :=
  ⟨x.toExtends,x.good,x.cost.trans (Nat.add_le_add_left he _)⟩

theorem pay_effect (a : Good h) (q : ℕ) : Effect h (h.pay q) q :=
  ⟨pay_ext _ _,a.pay q,le_rfl⟩

theorem push_effect (a : Good h) {c : Cell} (b : h.fits c) : Effect h (h.push c) 1 :=
  ⟨push_ext _ _,a.push b,le_rfl⟩

def link (g : Heap n) (k : ℕ) (z : Cell) :=
  (g.push (if k%2 = 0 then (g.top,z.2) else (z.1,g.top))).pay 1

def put (h : Heap n) : ℕ → ℕ → ℕ → Cell → Heap n
  | 0, _, _, c => h.push c
  | d+1, k, p, c =>
    let z := h.read p
    let g := h.put d (k/2) (if k%2 = 0 then z.1 else z.2) c
    g.link k z

theorem link_effect (a : Good g) (k : ℕ) {z : Cell} (hz : g.fits z) :
    Effect g (g.link k z) 2 := by
  have hf : g.fits (if k%2 = 0 then (g.top,z.2) else (z.1,g.top)) := by
    split
    · exact ⟨le_rfl,hz.2⟩
    · exact ⟨hz.1,le_rfl⟩
  have he := push_effect a hf
  exact he.thenDo (pay_effect he.good 1)

theorem put_effect (a : Good h) (d k p : ℕ) {c : Cell} (b : h.fits c) :
    Effect h (h.put d k p c) (2*d+1) := by
  induction d generalizing k p with
  | zero => exact push_effect a b
  | succ d ih =>
    rw [put]
    let z := h.read p
    have e := ih (k/2) (if k%2 = 0 then z.1 else z.2)
    exact (e.thenDo (link_effect e.good k (e.toExtends.fits (a.cells p)))).weaken (by omega)

theorem tip (h : Heap n) (d k p : ℕ) (c : Cell) (a : Good h) (b : h.fits c) :
    (h.put d k p c).read (h.top+1) = c := by
  induction d generalizing k p with
  | zero => simp [put]
  | succ d ih =>
    rw [put]
    let z := h.read p
    let x := if k%2 = 0 then z.1 else z.2
    have he := put_effect a d (k/2) x b
    have hl := link_effect he.good k (he.toExtends.fits (a.cells p))
    have hi : h.top+1 ≤ (h.put d (k/2) x c).top := by
      have ht (d k p : ℕ) : (h.put d k p c).top = h.top+d+1 := by
        induction d generalizing k p with
        | zero => simp [put]
        | succ d ih => simp only [put,link,top_pay,top_push,ih]; omega
      rw [ht]
      omega
    exact (hl.same _ hi).trans (ih _ _)

theorem seek_put (h : Heap n) (d k j p : ℕ) (c : Cell) (a : Good h) (b : h.fits c)
    (hk : k < 2^d) (hj : j < 2^d) :
    let g := h.put d k p c
    (g.seek d j g.top).1 = if j = k then h.top+1 else (h.seek d j p).1 := by
  induction d generalizing k j p with
  | zero =>
    rw [pow_zero] at hk hj
    simp [put,seek,show j = k by omega]
  | succ d ih =>
    rw [pow_succ] at hk hj
    let z := h.read p
    let x := if k%2 = 0 then z.1 else z.2
    let v := h.put d (k/2) x c
    have he := put_effect a d (k/2) x b
    have hl := link_effect he.good k (he.toExtends.fits (a.cells p))
    have hh : (v.link k z).read (v.link k z).top =
        if k%2 = 0 then (v.top,z.2) else (z.1,v.top) := by simp [link]
    have ht := hl.toExtends.seek he.good d (j/2) v.top le_rfl
    have h₁ := (he.toExtends.trans hl.toExtends).seek a d (j/2) z.1 (a.cells p).1
    have h₂ := (he.toExtends.trans hl.toExtends).seek a d (j/2) z.2 (a.cells p).2
    have hi : (v.seek d (j/2) v.top).1 =
        if j/2 = k/2 then h.top+1 else (h.seek d (j/2) x).1 :=
      ih _ _ _ (by omega) (by omega)
    change ((v.link k z).seek (d+1) j (v.link k z).top).1 = _
    rw [seek, hh]
    change _ = if j = k then _ else (h.seek d (j/2) (if j%2 = 0 then z.1 else z.2)).1
    change (v.link k z).seek d (j/2) v.top = v.seek d (j/2) v.top at ht
    change (v.link k z).seek d (j/2) z.1 = h.seek d (j/2) z.1 at h₁
    change (v.link k z).seek d (j/2) z.2 = h.seek d (j/2) z.2 at h₂
    by_cases h₃ : k%2 = 0 <;> by_cases h₄ : j%2 = 0 <;>
      simp only [h₃,h₄,ite_true,ite_false,ht,h₁,h₂,hi,x] <;>
      split_ifs <;> first | rfl | omega

end DyadicRank.Arena.Heap
