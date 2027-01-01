import MathProofs.DyadicRank.Certified

/-! Carry a workspace through the certified prime list. Only the residue
and the charge enter reconstruction. A workspace invariant suffices to
compare a run with the original stateless oracle, including the case
of an empty list. -/
namespace DyadicRank.Radix
variable {W : Type}

abbrev WorkingOracle (W : Type) := (q : ℕ) → q.Prime → W → (ℕ × ℕ) × W

def Refines (ok : W → Prop) (f : WorkingOracle W) (u : Oracle) : Prop :=
  ∀ q (hp : Nat.Prime q) a, ok a → (f q hp a).1 = u q hp ∧ ok (f q hp a).2

/-- As in consume, process the tail first. Its last workspace is the
only workspace passed to the head. -/
def consumeWith (b k B : ℕ) (f : WorkingOracle W) (a : W) :
    (qs : List ℕ) → (∀ q ∈ qs, q.Prime) → (State × ℕ) × W
  | [], _ => ((⟨1,0,0⟩,0),a)
  | q::qs, h =>
    let s := consumeWith b k B f a qs (fun p hp => h p (List.mem_cons_of_mem _ hp))
    let y := f q (h q List.mem_cons_self) s.2
    ((step b k B q y.1.1 s.1.1,y.1.2+s.1.2),y.2)

theorem consumeWith_spec (b k B : ℕ) {f : WorkingOracle W} {u : Oracle}
    {ok : W → Prop} (hf : Refines ok f u) {a : W} (ha : ok a)
    (qs : List ℕ) (h : ∀ q ∈ qs, q.Prime) :
    (consumeWith b k B f a qs h).1 = consume b k B u qs h ∧
      ok (consumeWith b k B f a qs h).2 := by
  induction qs with
  | nil => exact ⟨rfl,ha⟩
  | cons q qs ih =>
    have ht : ∀ p ∈ qs, Nat.Prime p := fun p hp => h p (List.mem_cons_of_mem _ hp)
    obtain ⟨es,hs⟩ := ih ht
    obtain ⟨ey,hy⟩ := hf q (h q List.mem_cons_self) _ hs
    refine ⟨?_,hy⟩
    simp only [consumeWith,consume,es,ey]

def generateWith (σ : PrimeTable.Screening) (D : ℕ) (hd : 0 < D) (b k B : ℕ)
    (f : WorkingOracle W) (a : W) :=
  let ps := σ.run D (requests B)
  let s := consumeWith b k B f a ps.1 (certified σ D B hd)
  let t := Wide.finish k B s.1.1.value
  ((t.1,s.1.2+(s.1.1.columns+t.2)+ps.2),s.2)

theorem generateWith_spec (σ : PrimeTable.Screening) (D : ℕ) (hd : 0 < D) (b k B : ℕ)
    {f : WorkingOracle W} {u : Oracle} {ok : W → Prop} (hf : Refines ok f u)
    {a : W} (ha : ok a) :
    (generateWith σ D hd b k B f a).1 = generate σ D hd b k B u ∧
      ok (generateWith σ D hd b k B f a).2 := by
  obtain ⟨he,hs⟩ := consumeWith_spec b k B hf ha _ (certified σ D B hd)
  refine ⟨?_,hs⟩
  simp only [generateWith,generate,he]

end DyadicRank.Radix
