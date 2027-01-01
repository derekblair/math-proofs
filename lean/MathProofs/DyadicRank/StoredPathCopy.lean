import MathProofs.DyadicRank.StoredPathTree

/-! Read both children before descending. Keep the sibling pointer,
and on return allocate a new parent above the updated path. No node
of the old version is overwritten. -/
noncomputable section
namespace DyadicRank.StoredPath
open Route (Trie)
open StoredTrie (follow node)
variable {α : Type} {A d p x y c : ℕ} {s : Heap} {R : Payload α} {b : Trie α}

def parent (A x y c : ℕ) (s : Heap) :=
  (s.endPos,tick (emit A x y 0 s) (c+2*A+5))

theorem parent_spec {l r : Trie α} (hs : Stable A R) (hl : Tree A R s d l x)
    (hr : Tree A R s d r y) (hc : c ≤ 2*node A) (hm : Room A s 1) :
    let z := parent A x y c s
    Step A s z.2 1 ∧ Tree A R z.2 (d+1) (.fork l r) z.1 := by
  obtain ⟨he,hi⟩ := emit_spec hl.fits hr.fits (by decide : 0 < 2^1) hm
  have ht : Step A s (parent A x y c s).2 1 := by
    refine ⟨he.up,he.bound,he.edit,?_⟩
    have hf := (StoredTrie.place_spec hl.fits hr.fits (by decide : 0 < 2^1) hm.pos
      (by simpa using hm.size) (by simpa using hm.fits)).2.2.2
    dsimp only [parent,tick,emit]
    rw [hf,Nat.one_mul,rate]
    omega
  exact ⟨ht,.fork hi (hl.keep hs ht) (hr.keep hs ht)⟩

def insert (A x y : ℕ) : ℕ → ℕ → ℕ → Heap → ℕ × Heap
  | 0, _, _, s => (s.endPos,emit A x y 1 s)
  | d+1, j, p, s =>
    let l := follow A s.mem p 0
    let r := follow A s.mem p 1
    if j%2 = 0 then
      let t := insert A x y d (j/2) l.1 s
      parent A t.1 r.1 (l.2+r.2) t.2
    else
      let t := insert A x y d (j/2) r.1 s
      parent A l.1 t.1 (l.2+r.2) t.2

theorem insert_spec {v : α} (hs : Stable A R) (hv : R s v x y)
    (hx : x < 2^A) (hy : y < 2^A) (h : Tree A R s d b p)
    (hm : Room A s (d+1)) (j : ℕ) :
    let z := insert A x y d j p s
    Step A s z.2 (d+1) ∧ Tree A R z.2 d (Trie.put d j v b).1 z.1 := by
  induction d generalizing b p j with
  | zero =>
    obtain ⟨ht,hi⟩ := emit_spec hx hy (by decide : 1 < 2^1) hm
    exact ⟨ht,.leaf hi (hs hv ht)⟩
  | succ d ih =>
    obtain ⟨hl,hr,hc⟩ := children h
    have hm' := hm.less (Nat.le_succ (d+1))
    by_cases he : j%2 = 0
    · obtain ⟨ht,hi⟩ := ih hl hm' (j/2)
      obtain ⟨ha,hb⟩ := parent_spec (R := R) hs hi (hr.keep hs ht) hc (ht.next hm)
      simp only [insert,Trie.put,he,ite_true]
      exact ⟨ht.thenDo ha,hb⟩
    · obtain ⟨ht,hi⟩ := ih hr hm' (j/2)
      obtain ⟨ha,hb⟩ := parent_spec (R := R) hs (hl.keep hs ht) hi hc (ht.next hm)
      simp only [insert,Trie.put,he,ite_false]
      exact ⟨ht.thenDo ha,hb⟩

end DyadicRank.StoredPath
