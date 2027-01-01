import MathProofs.DyadicRank.Ballot

/-! The merge tree exchanges arrays of candidate identifiers. Slots
counts all candidate and winner writes plus the encoded Gram payloads,
even if the storage of a completed batch is never reclaimed. -/
noncomputable section
namespace DyadicRank.Cache
open Finset Arena PrimeTable
variable {I : Type} [DecidableEq I] [Fintype I]

structure Winners (I : Type) where
  ids : Array I
  reads : ℕ
  adder : ℕ
  algebra : ℕ
  slots : ℕ

def vector (s : Finset I) := s.toList.toArray
def keys (v : Array I) := v.toList.toFinset

omit [Fintype I] in
theorem keys_vector (s : Finset I) : keys (vector s) = s := by simp [keys,vector]

omit [Fintype I] [DecidableEq I] in
theorem vector_size (s : Finset I) : (vector s).size = s.card := by simp [vector]

def forget (x : Winners I) : Run I :=
  ⟨keys x.ids,x.reads,x.adder,x.algebra⟩

def process (ps : List ℕ) (W : ℕ) (a : I → I → Arena.Sum) (input : Array I) :=
  let s := keys input
  let z := square a s
  let m := encode (bits W) z
  let t := vote ps W s m
  let ids := vector t.1
  Winners.mk ids (total Arena.Sum.reads z) (total Arena.Sum.columns z) t.2
    (input.size + m.size + ids.size)

variable {W n : ℕ} {a : I → I → Arena.Sum}

theorem process_eq (h : Valid W a) (hn : Fintype.card I ≤ n) (s : Finset I) :
    forget (process (bank n W).1 W a (vector s)) = batch W a s := by
  simp only [process,forget,keys_vector,vote_eq h s n hn,square_total,batch]

theorem slots_le (h : Valid W a) (ps : List ℕ) (s : Finset I) :
    let u := process ps W a (vector s)
    u.slots ≤ 3*u.reads := by
  simp only [process,keys_vector,vector_size,square_total]
  have he := vote_size ps W s (encode (bits W) (square a s))
  have hs : (encode (bits W) (square a s)).size = s.card*s.card := by
    rw [square,fetch_size,Fintype.card_coe]
  have ht := box_ge h s s
  have hc : s.card ≤ s.card*s.card := by nlinarith
  omega

def choose (ps : List ℕ) (W : ℕ) (a : I → I → Arena.Sum) : ℕ → List I → Winners I
  | 0, vs => process ps W a (vector vs.toFinset)
  | d+1, vs =>
    let l := choose ps W a d (left vs)
    let r := choose ps W a d (right vs)
    let t := process ps W a (vector (keys l.ids ∪ keys r.ids))
    ⟨t.ids,t.reads+(l.reads+r.reads),t.adder+(l.adder+r.adder),
      t.algebra+(l.algebra+r.algebra),t.slots+(l.slots+r.slots)⟩

theorem choose_eq (h : Valid W a) (hn : Fintype.card I ≤ n) (d : ℕ) (vs : List I) :
    forget (choose (bank n W).1 W a d vs) = execute W a d vs := by
  induction d generalizing vs with
  | zero => exact process_eq h hn _
  | succ d ih =>
    rw [choose,execute,← ih,← ih]
    simp only [forget]
    have ht := process_eq h hn
    unfold forget at ht
    rw [← ht]

theorem choose_slots (h : Valid W a) (ps : List ℕ) (d : ℕ) (vs : List I) :
    let t := choose ps W a d vs
    t.slots ≤ 3*t.reads := by
  induction d generalizing vs with
  | zero => exact slots_le h _ _
  | succ d ih =>
    simp only [choose,Nat.mul_add]
    exact Nat.add_le_add (slots_le h _ _) (Nat.add_le_add (ih _) (ih _))

end DyadicRank.Cache
