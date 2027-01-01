import MathProofs.DyadicRank.FlatCappedHead
import MathProofs.DyadicRank.FlatInPlaceFirst

/-! A receipt records what happened to the intervening commands
and protects the word independently of the completion flag. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word)
open Cache.Slots.Deferred (cursorWidth)
variable {A B w : ℕ} {x : Word w} {front rest ops : List Op}

def cappedPrice (A w : ℕ) (front rest : List Op) :=
  cutPrice A front rest + price (footprint front) *
    headContacts (need start front).1 (need start front).2 w

structure Receipt (A B : ℕ) (front rest : List Op) (r : (Bool × Deck) × ℕ) (x : Word w) :
    Prop where
  fits : footprint front ≤ B
  beyond : Beyond B front rest
  complete : r.1.1 = true ↔ rest = []
  size : r.1.2.tape.length = footprint front
  cost : r.2 + pullPrice r.1.2 w ≤ cappedPrice A w front rest
  held : ∃ q : Pool r.1.2.slots r.1.2.bits, Image 0 q r.1.2.tape.toArray ∧
    Matches q (front.foldl Demand.next start) ∧ q.read 0 w = some x

theorem Cut.receipt (hc : Cut A blank (.put w x :: front) rest)
    (ha : B+1 = 2^A) (hw : 0 < w) (hf : positive front) (hr : positive rest)
    (hi : Op.drop 0 ∉ front) :
    let cmds := Op.put w x :: front
    Receipt A B cmds rest (finiteRun A blank (cmds ++ rest)) x := by
  have ho : positive (.put w x :: front) := ⟨hw,hf⟩
  obtain ⟨hb,hn⟩ := (cut_iff (positive_join ho hr) ha).mp hc
  obtain ⟨hv,ht,hp⟩ := hc.prefix ho ha
  have hl := (from_zero ho).1
  obtain ⟨_,hm,hd,_⟩ := history #[] ho
  obtain ⟨q,g,f,hx⟩ := first_word #[] hw x hf hi
  refine ⟨hb,hn,ht,?_,Nat.add_le_add hp ?_,?_⟩
  · rw [hv]
    exact hl
  · rw [hv]
    change price (drive (beginAt #[]) (.put w x :: front)).1.data.size *
      headContacts (drive (beginAt #[]) (.put w x :: front)).1.slots
        (drive (beginAt #[]) (.put w x :: front)).1.bits w ≤ _
    exact le_of_eq (by rw [hl,hm,hd])
  · rw [hv]
    exact ⟨q,g,f,hx⟩

theorem capped_word (ha : B+1 = 2^A) (hw : 0 < w) (x : Word w)
    (hs : cursorWidth w+w ≤ B) (ho : positive ops) (hi : Op.drop 0 ∉ ops) :
    ∃ front rest, ops = front ++ rest ∧ Receipt A B (.put w x :: front) rest
      (finiteRun A blank (.put w x :: ops)) x := by
  obtain ⟨front,rest,he,hc⟩ := first_cut ha x ops hs
  subst ops
  obtain ⟨hf,hr⟩ := positive_parts ho
  have hn : Op.drop 0 ∉ front := fun h => hi (List.mem_append.mpr (Or.inl h))
  exact ⟨front,rest,rfl,hc.receipt ha hw hf hr hn⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
