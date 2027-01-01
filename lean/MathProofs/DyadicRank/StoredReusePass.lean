import MathProofs.DyadicRank.StoredReuseLinks

/-! Follow the stored links for exactly the descriptor count. At the
turnaround the reversed chain is the input for the backward pass.
Afterwards every link and every unrelated word is as before. -/
noncomputable section
namespace DyadicRank.StoredReuse
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredBit.Stream (get set)
variable {α : Type} {w : ℕ} {xs ys : List ℕ} {b : Bank}

theorem pass_spec (act : α → ℕ → α) (d : α)
    (hf : fits w b.size (xs ++ ys)) (hn : (xs ++ ys).Nodup)
    (hx : linked w b xs) (hy : linked w b ys) :
    let s := pass w act xs.length ⟨b,first xs,first ys,d⟩
    s.next = 0 ∧ s.prev = first (xs.reverse ++ ys) ∧ s.data = xs.foldl act d ∧
      s.links.size = b.size ∧ linked w s.links (xs.reverse ++ ys) ∧
      ∀ i, (∀ j ∈ xs, i ≠ j-4) → get w s.links i = get w b i := by
  induction xs generalizing ys b d with
  | nil => exact ⟨rfl,rfl,rfl,rfl,hy,fun _ _ => rfl⟩
  | cons j xs ih =>
    let c := set w b (j-4) (first ys)
    obtain ⟨hs,hx',hy',he⟩ := link_step hf hn hx hy
    have hp : (xs ++ j :: ys).Perm ((j :: xs) ++ ys) := List.perm_middle
    have hf' : fits w c.size (xs ++ j :: ys) := by
      unfold c
      rw [hs]
      exact fun k hk => hf k (hp.mem_iff.mp hk)
    obtain ⟨ha,hz,hd,hc,hl,hr⟩ := ih (act d j) hf' (hp.nodup_iff.mpr hn) hx' hy'
    have hstep : pass w act (j :: xs).length ⟨b,first (j :: xs),first ys,d⟩ =
        pass w act xs.length ⟨c,first xs,j,act d j⟩ := by
      have h : get w b (j-4) = first xs := hx.1
      change pass w act xs.length ⟨c,get w b (j-4),j,act d j⟩ = _
      rw [h]
    rw [hstep, List.reverse_cons, List.append_assoc, List.singleton_append]
    refine ⟨ha,hz,hd,hc.trans hs,hl,fun i hi => ?_⟩
    exact (hr i (fun k hk => hi _ (List.mem_cons_of_mem _ hk))).trans
      (he i (hi _ List.mem_cons_self))

theorem link_unique {c : Bank} (h : linked w b xs) (g : linked w c xs)
    {j : ℕ} (hj : j ∈ xs) : get w b (j-4) = get w c (j-4) := by
  induction xs with
  | nil => cases hj
  | cons k xs ih =>
    rcases List.mem_cons.mp hj with rfl | h'
    · exact h.1.trans g.1.symm
    · exact ih h.2 g.2 h'

def twice (w : ℕ) (f g : α → ℕ → α) (count j : ℕ) (b : Bank) (d : α) :=
  let a := pass w f count ⟨b,j,0,d⟩
  pass w g count ⟨a.links,a.prev,0,a.data⟩

theorem restored (f g : α → ℕ → α) (d : α) (hf : fits w b.size xs)
    (hn : xs.Nodup) (h : linked w b xs) :
    let s := twice w f g xs.length (first xs) b d
    s.next = 0 ∧ s.prev = first xs ∧ s.data = xs.reverse.foldl g (xs.foldl f d) ∧
      s.links.size = b.size ∧ linked w s.links xs ∧ ∀ i, get w s.links i = get w b i := by
  have forward := pass_spec (ys := []) f d (by rwa [List.append_nil])
    (by rwa [List.append_nil]) h trivial
  simp only [List.append_nil] at forward
  obtain ⟨_,hp,hd,hs,hx,hr⟩ := forward
  have back := pass_spec (ys := []) g (xs.foldl f d)
    (by rw [List.append_nil, hs]; exact fun i hi => hf i (List.mem_reverse.mp hi))
    (by simpa using hn) hx trivial
  simp only [List.reverse_reverse, List.length_reverse, List.append_nil] at back
  obtain ⟨hz,hp',hd',hs',hx',hr'⟩ := back
  simp only [twice, show (0 : ℕ) = first [] from rfl, hp, hd]
  refine ⟨hz,hp',hd',hs'.trans hs,hx',fun i => ?_⟩
  by_cases hi : ∃ j ∈ xs, i = j-4
  · obtain ⟨j,hj,rfl⟩ := hi
    exact link_unique hx' h hj
  · have ho : ∀ j ∈ xs, i ≠ j-4 := fun j hj e => hi ⟨j,hj,e⟩
    exact (hr' i (fun j hj => ho j (List.mem_reverse.mp hj))).trans (hr i ho)

end DyadicRank.StoredReuse
