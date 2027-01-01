import MathProofs.DyadicRank.StoredBitSlab

/-! In the reusable doubled callee a result address j carries its link
at j-4. Read that link before replacing it. The payload fold is kept
separate from the link bank, so it cannot overwrite a pending link. -/
noncomputable section
namespace DyadicRank.StoredReuse
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredBit.Stream (get set set_spec)

def first (xs : List ℕ) := xs.headD 0

def linked (w : ℕ) (b : Bank) : List ℕ → Prop
  | [] => True
  | j :: xs => get w b (j-4) = first xs ∧ linked w b xs

def fits (w size : ℕ) (xs : List ℕ) :=
  ∀ j ∈ xs, 5 ≤ j ∧ j < 2^w ∧ (j+2)*w ≤ size

variable {α : Type}

structure State (α : Type) where
  links : Bank
  next : ℕ
  prev : ℕ
  data : α

def pass (w : ℕ) (act : α → ℕ → α) : ℕ → State α → State α
  | 0, s => s
  | k+1, s =>
    let i := s.next - 4
    pass w act k ⟨set w s.links i s.prev, get w s.links i, s.next, act s.data s.next⟩

variable {w size j : ℕ} {xs ys : List ℕ} {b c : Bank}

theorem first_lt (h : fits w size xs) : first xs < 2^w := by
  cases xs with
  | nil => exact Nat.two_pow_pos _
  | cons x xs => exact (h x List.mem_cons_self).2.1

theorem linked.keep (h : linked w b xs)
    (he : ∀ k ∈ xs, get w c (k-4) = get w b (k-4)) : linked w c xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨(he x List.mem_cons_self).trans h.1,
      ih h.2 (fun k hk => he k (List.mem_cons_of_mem _ hk))⟩

theorem link_step (hf : fits w b.size ((j :: xs) ++ ys))
    (hn : ((j :: xs) ++ ys).Nodup) (hx : linked w b (j :: xs)) (hy : linked w b ys) :
    let c := set w b (j-4) (first ys)
    c.size = b.size ∧ linked w c xs ∧ linked w c (j :: ys) ∧
      ∀ i, i ≠ j-4 → get w c i = get w b i := by
  obtain ⟨_,_,hb⟩ := hf j List.mem_cons_self
  have ht : fits w b.size ys := fun a ha => hf a (List.mem_append_right _ ha)
  obtain ⟨hs,hv,he⟩ := set_spec ((Nat.mul_le_mul_right w
    (show j-4+1 ≤ j+2 by omega)).trans hb) (first_lt ht)
  have he' (k : ℕ) (hk : k ∈ xs ++ ys) :
      get w (set w b (j-4) (first ys)) (k-4) = get w b (k-4) := by
    have hj := (hf j List.mem_cons_self).1
    have hk' := (hf k (List.mem_cons_of_mem _ hk)).1
    have hne : j ≠ k := fun e => (List.nodup_cons.mp hn).1 (e.symm ▸ hk)
    exact he _ (by omega)
  exact ⟨hs, linked.keep hx.2 (fun k hk => he' k (List.mem_append_left _ hk)),
    ⟨hv, hy.keep (fun k hk => he' k (List.mem_append_right _ hk))⟩, he⟩

end DyadicRank.StoredReuse
