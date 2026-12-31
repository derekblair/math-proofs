import MathProofs.DyadicRank.StoredOperandScan

/-! The scanner only receives the row's start address and a
uniform fuel. Preparing that address uses a single pass over the
reversed list, including the null entry for an empty list. -/
noncomputable section
namespace DyadicRank.StoredOperand
open Arena (Word)
open Batch (bits)
open StoredLayer (Token)
open StoredPath (Heap PanelAt)
open StoredHead (Points write write_spec line stamp)
open Route (Input panel)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I : Type} {n b q A u H k : ℕ} {s : Heap} {m a : Bank} {N : Input n}
variable {xs ys : List (Fin n)} {f : Fin n → ZMod q}

def project (A u b : ℕ) (d m a : Bank) (g : Fin n → I) (c : Option (Word H)) :=
  row A u b d m a g (n+1) c [.lit 0]

theorem project_spec (hp : PanelAt A s (panel N xs ys).1 u) (hi : Image b xs f m)
    (g : Fin n → I) (l : List (Fin n)) {c : Option (Word H)}
    (hr : Points a c l.reverse) (hl : l.length ≤ n) :
    let z := project A u b s.mem m a g c
    z.1 = rowTokens b f g xs l ∧ z.2 ≤ (l.length+1)*rate A H n b := by
  obtain ⟨k,rfl,hr⟩ := hr
  have ht : l.reverse.length < n+1 := by rw [List.length_reverse]; omega
  obtain ⟨he,hc⟩ := row_spec hp hi g l.reverse [] hr ht
  rw [List.reverse_reverse,List.append_nil] at he
  rw [List.length_reverse] at hc
  exact ⟨he,hc⟩

theorem write_row (l : List (Fin n)) (hm : k+(l.length+1)*bits n ≤ a.size)
    (ha : k+(l.length+1)*bits n < 2^H) :
    let z := write (line l.reverse) (addr H k) a
    Window k (k+(l.length+1)*bits n) a z.1 ∧ Points z.1 (addr H k) l.reverse ∧
      z.2.2 = (l.length+1)*stamp H n := by
  have he : (line l.reverse).length = l.length+1 := by simp [line]
  rw [← he] at hm ha
  obtain ⟨hw,hp,_,hc⟩ := write_spec (line l.reverse) hm ha
  rw [he] at hw hc
  exact ⟨hw,⟨k,rfl,hp⟩,hc⟩

end DyadicRank.StoredOperand
