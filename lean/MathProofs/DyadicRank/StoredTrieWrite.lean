import MathProofs.DyadicRank.StoredTrieImage

/-! The two child results supply the pointers for their parent.
Each child receives the previous free address. The writer needs
neither subtree sizes nor a separate map of node locations. -/
noncomputable section
namespace DyadicRank.StoredTrie
open Route (Trie)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {α : Type} {A c : ℕ} {m : Bank}

def join (A : ℕ) (a b : Result) :=
  let u := place A a.root b.root 0 b.next b.mem
  { u with fee := a.fee+b.fee+u.fee }

def write (A : ℕ) : Trie α → ℕ → Bank → Result
  | .nil, c, m => ⟨0,c,m,0⟩
  | .leaf _, c, m => place A 0 0 1 c m
  | .fork l r, c, m =>
    let a := write A l c m
    let b := write A r a.next a.mem
    join A a b

def Written (A c : ℕ) (m : Bank) (t : Trie α) (z : Result) :=
  z.next = c+t.size*stride A ∧ Image A z.next z.mem t z.root ∧
    Window c z.next m z.mem ∧ z.fee = t.size*buildRate A

theorem join_spec {l r : Trie α} {a b : Result} (hc : 0 < c)
    (hm : c+(Trie.fork l r).size*stride A ≤ m.size)
    (ha : c+(Trie.fork l r).size*stride A < 2^A)
    (hl : Written A c m l a) (hr : Written A a.next a.mem r b) :
    Written A c m (.fork l r) (join A a b) := by
  obtain ⟨ea,ia,wa,fa⟩ := hl
  obtain ⟨eb,ib,wb,fb⟩ := hr
  have he : b.next+stride A = c+(Trie.fork l r).size*stride A := by
    rw [eb,ea,Trie.size]
    ring
  have hv : c ≤ a.next := ea.symm ▸ Nat.le_add_right _ _
  have hw : a.next ≤ b.next := eb.symm ▸ Nat.le_add_right _ _
  obtain ⟨et,it,wt,ft⟩ := place_spec ia.lt ib.lt (by decide : 0 < 2^1)
    (hc.trans_le (hv.trans hw)) ((he.trans_le hm).trans_eq (wb.size.trans wa.size).symm)
    (he.trans_lt ha)
  have hp := Nat.le_add_right b.next (stride A)
  have iw := (ia.preserve wb hw).preserve wt hp
  have iz := ib.preserve wt hp
  dsimp only [Written,join]
  rw [et,ft,fa,fb]
  refine ⟨he,.fork it iw iz,?_,?_⟩
  · exact (wa.widen le_rfl (hw.trans hp)).trans
      ((wb.widen hv hp).trans (wt.widen (hv.trans hw) le_rfl))
  · rw [Trie.size]
    ring

theorem written (t : Trie α) (hc : 0 < c) (hm : c+t.size*stride A ≤ m.size)
    (ha : c+t.size*stride A < 2^A) : Written A c m t (write A t c m) := by
  induction t generalizing c m with
  | nil =>
    simp only [Written,write,Trie.size,Nat.zero_mul,Nat.add_zero]
    exact ⟨trivial,.nil,Window.refl _ _ _,trivial⟩
  | leaf v =>
    simp only [Trie.size,Nat.one_mul] at hm ha
    have hz := Nat.two_pow_pos A
    obtain ⟨he,hi,hw,hf⟩ := place_spec hz hz (by decide : 1 < 2^1) hc hm ha
    simp only [Written,write,he,Trie.size,Nat.one_mul]
    exact ⟨trivial,.leaf v hi,hw,hf⟩
  | fork l r il ir =>
    have h : c+l.size*stride A+r.size*stride A ≤ c+(Trie.fork l r).size*stride A := by
      rw [Trie.size,Nat.succ_mul,Nat.add_mul]
      omega
    have hc' := Nat.le_add_right (c+l.size*stride A) (r.size*stride A)
    have hl := il hc ((hc'.trans h).trans hm) ((hc'.trans h).trans_lt ha)
    let a := write A l c m
    have he : a.next = c+l.size*stride A := hl.1
    have hv : a.next+r.size*stride A ≤ c+(Trie.fork l r).size*stride A := he.symm ▸ h
    have hr := ir (c := a.next) (m := a.mem) (by omega)
      ((hv.trans hm).trans_eq hl.2.2.1.size.symm) (hv.trans_lt ha)
    exact join_spec hc hm ha hl hr

theorem write_spec (t : Trie α) (hc : 0 < c) (hm : c+t.size*stride A ≤ m.size)
    (ha : c+t.size*stride A < 2^A) :
    let z := write A t c m
    z.next = c+t.size*stride A ∧ Image A (c+t.size*stride A) z.mem t z.root ∧
      Window c (c+t.size*stride A) m z.mem ∧ z.fee = t.size*buildRate A := by
  obtain ⟨he,hi,hw,hf⟩ := written t hc hm ha
  rw [he] at hi hw
  exact ⟨he,hi,hw,hf⟩

end DyadicRank.StoredTrie
