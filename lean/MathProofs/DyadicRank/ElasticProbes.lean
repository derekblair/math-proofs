import MathProofs.DyadicRank.ElasticTrace

/-! Count individual transfers on the bit array. Charge a new zero
for every push, separately from overwriting that bit. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic
open Arena (Word narrow)
open Slab (fetch put fetch_probes put_probes)
variable {w : ℕ}

def Store.insertCost (s : Store w) :=
  min (s.next+1) s.count + (if s.next = s.count then w+1 else 0) + w + 1

def Store.meterInsert (s : Store w) (x : Word w) : (ℕ × Store w) × ℕ :=
  let i := scan w s.bits s.count 0
  let t := s.room i.1
  let b := put w (start w i.1+1) x t.bits
  let c := put 1 (start w i.1) (narrow 1 1) b.1
  ((i.1,⟨t.count,c.1⟩),i.2 + (if i.1 = s.count then w+1 else 0) + b.2 + c.2)

theorem meterInsert_eq (s : Store w) (x : Word w) :
    s.meterInsert x = ((s.next,s.insert x),s.insertCost) := by
  simp only [Store.meterInsert,put_probes,(next_spec s).2.2.2,Store.insertCost,
    Store.insert,Store.next,write,Slab.store]
  rfl

def Store.meterRead (s : Store w) (i : ℕ) : Option (Word w) × ℕ :=
  if i < s.count then
    let t := fetch 1 (start w i) s.bits
    if t.1.val = 1 then
      let b := fetch w (start w i+1) s.bits
      (some b.1,t.2+b.2)
    else (none,t.2)
  else (none,0)

def Store.meterRetire (s : Store w) (i : ℕ) : (Bool × Store w) × ℕ :=
  if i < s.count then
    let t := fetch 1 (start w i) s.bits
    if t.1.val = 1 then
      let b := put 1 (start w i) (narrow 1 0) s.bits
      ((true,⟨s.count,b.1⟩),t.2+b.2)
    else ((false,s),t.2)
  else ((false,s),0)

theorem meters (s : Store w) (i : ℕ) :
    s.meterRead i = (s.read i,if s.read i ≠ none then 1+w else if i < s.count then 1 else 0) ∧
    s.meterRetire i = (s.retire i,if s.read i ≠ none then 2 else if i < s.count then 1 else 0) := by
  simp only [Store.meterRead,Store.meterRetire,fetch_probes,put_probes,Store.retire,
    Store.read,view,flag,Slab.load,Slab.store]
  by_cases hi : i < s.count
  · by_cases hf : (fetch 1 (start w i) s.bits).1.val = 1 <;> simp [hi,hf]
  · simp [hi]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic
