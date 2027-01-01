import MathProofs.DyadicRank.StoredPathRow

/-! On an accepted key insert the dictionary entry and link the old
head behind the new key. A rejected occurrence needs only probes. -/
noncomputable section
namespace DyadicRank.StoredPath
open Route (Row height member insertKey Good)
variable {n A : ℕ} {r : Row n} {ok : Fin n → Bool} {m : Option ℕ}

structure Line where
  seen : ℕ
  keys : ℕ
  heap : Heap

def add (A : ℕ) (v : Fin n) (z : Line) : Line :=
  let u := insert A 0 0 (height n) v.val z.seen z.heap
  ⟨u.1,u.2.endPos,emit A v.val z.keys 0 u.2⟩

theorem add_spec {z : Line} (hn : n ≤ 2^A) (v : Fin n)
    (h : RowAt A z.heap r z.seen z.keys) (hm : Room A z.heap (height n+1+1))
    (hl : (v::r.keys).length ≤ n) (c : ℕ) :
    let a := add A v z
    Step A z.heap a.heap (height n+1+1) ∧
      RowAt A a.heap ⟨v::r.keys,(Route.write r.seen v ()).1,c⟩ a.seen a.keys := by
  have hp := Nat.two_pow_pos A
  obtain ⟨ht,hi⟩ := insert_spec (R := blank) (v := ()) (blank_stable A) ⟨rfl,rfl⟩
    hp hp h.seen (hm.less (Nat.le_succ _)) v.val
  obtain ⟨he,hc⟩ := emit_spec (v.isLt.trans_le hn) h.keys.fits (by decide : 0 < 2^1)
    (ht.next hm)
  exact ⟨ht.thenDo he,hi.keep (blank_stable A) he,
    .cons hc (h.keys.keep (ht.thenDo he)),hl⟩

def extend (A : ℕ) (m : Option ℕ) (v : Fin n) (z : Line) : Line :=
  let a := allow A z.heap m v
  let b := test A z.heap z.seen v
  let t := {z with heap := tick z.heap (a.2+b.2+1)}
  if a.1 && !b.1 then add A v t else t

theorem extend_spec {z : Line} (hn : n ≤ 2^A) (v : Fin n)
    (h : RowAt A z.heap r z.seen z.keys) (hf : FilterAt A z.heap m ok)
    (hg : Good r) (hm : Room A z.heap ((insertKey v (ok v) r).cost-r.cost)) :
    let a := extend A m v z
    Step A z.heap a.heap ((insertKey v (ok v) r).cost-r.cost) ∧
      RowAt A a.heap (insertKey v (ok v) r) a.seen a.keys := by
  obtain ⟨ea,ha⟩ := allow_spec hf v
  obtain ⟨eb,hb⟩ := test_spec h.seen v
  have ht := tick_spec z.heap (pair_le ha hb)
  let t := {z with heap := tick z.heap ((allow A z.heap m v).2+(test A z.heap z.seen v).2+1)}
  have hu : RowAt A t.heap r t.seen t.keys := h.keep ht
  dsimp only [extend]
  rw [ea,eb]
  by_cases he : (ok v && !member r v) = true <;> unfold member at he
  · have hl : (v::r.keys).length ≤ n := by
      have hd := (Route.insert_ok v (ok v) r hg).1.1
      simp only [insertKey,he,ite_true] at hd
      exact (List.toFinset_card_of_nodup hd).symm.trans_le
        ((Finset.card_le_univ _).trans (Fintype.card_fin _).le)
    simp only [insertKey,member,he,ite_true,Route.fetch_cost,Route.write_cost] at hm ⊢
    obtain ⟨hs,hi⟩ := add_spec hn v hu (ht.next (hm.less (by omega))) hl
      (r.cost+(height n+1)+(height n+1)+1+(height n+1))
    exact ⟨(ht.thenDo hs).more (by omega),hi⟩
  · simp only [insertKey,member,he,Bool.false_eq_true,ite_false,Route.fetch_cost]
    exact ⟨ht.more (by omega),hu.seen,hu.keys,hu.len⟩

end DyadicRank.StoredPath
