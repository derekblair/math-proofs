import MathProofs.DyadicRank.StoredIndexStart

/-! Install the enlarged host before the first request. Neither
a field rank drop nor a change of rectangle body moves a root. -/
noncomputable section
namespace DyadicRank.StoredIndex
open Route (Input)
open StoredDispatch (source)
open StoredPad (hostList)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p b r : ℕ} {N : Input n} {g : Bank} {s : Space}

def launch (o : Order (Fin n)) (N : Input n) (e p b r : ℕ) (d : Bank)
    (s : Space) : Machine n p :=
  if h : 0 < n then
    let a : Fin n := ⟨0,h⟩
    let t := start (StoredPad.order o) (hostList N a) (e+2*n) p b r (source n e d) s
    let F := fun q x =>
      let v := t.run q x
      let z := StoredNet.wrap a v.1
      (z.1,v.2.1,v.2.2+z.2)
    ⟨F,t.setup,t.roots⟩
  else ⟨fun _ x => (StoredPad.empty n p,x,0),0,0⟩

theorem launch_spec (o : Order (Fin n)) (N : Input n) (p b r : ℕ) (d : Bank)
    (hs : Fits (n+n) (Arena.entries N+2*n) s) :
    let e := Arena.entries N
    let a := launch o N e p b r d s
    let t := StoredDispatch.launch o N e p b r d
    a.run = t.1 ∧ a.setup ≤ t.2 + storeFee (n+n) (e+2*n) ∧
      a.roots ≤ rootFee (n+n) (e+2*n) := by
  by_cases h : 0 < n
  · let u : Fin n := ⟨0,h⟩
    have hv := StoredPad.entries_eq N u
    have ht := start_spec (StoredPad.order o) (hostList N u) p b r
      (source n (Arena.entries N) d) (s := s) (by rw [hv]; exact hs)
    rw [hv] at ht
    obtain ⟨he,hc,hr⟩ := ht
    simp only [launch,StoredDispatch.launch,dite_eq_left h]
    refine ⟨?_,hc,hr⟩
    simp only [u] at he
    rw [he]
  · dsimp only
    rw [launch,StoredDispatch.launch,dite_eq_right h,dite_eq_right h]
    exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩

def prepare (o : Order (Fin n)) (e p b r w : ℕ) (g d : Bank) (s : Space) : Machine n p :=
  let a := StoredRaw.read n e g
  let t := launch o a.1 e p b r d s
  let F := fun q x =>
    let v := t.run q x
    (v.1,v.2.1,v.2.2+v.1.code.length*w)
  ⟨F,a.2+t.setup,t.roots⟩

def initial (n e : ℕ) := StoredDispatch.initial n e + storeFee (n+n) (e+2*n)

theorem prepare_spec (o : Order (Fin n)) (p b r w : ℕ)
    (hg : MomentStream.Encoded N g) (d : Bank) (hs : Fits (n+n) (Arena.entries N+2*n) s) :
    let e := Arena.entries N
    let a := prepare o e p b r w g d s
    a.run = (StoredDispatch.generate o e p b r w g d).1 ∧ a.setup ≤ initial n e ∧
      a.roots ≤ rootFee (n+n) (e+2*n) := by
  obtain ⟨he,hc,hr⟩ := launch_spec o N p b r d hs
  dsimp only [prepare,StoredDispatch.generate]
  rw [StoredRaw.read_spec hg]
  dsimp only
  rw [he]
  refine ⟨rfl,?_,hr⟩
  rw [initial,StoredDispatch.initial,Nat.add_assoc]
  exact Nat.add_le_add_left (hc.trans (Nat.add_le_add_right
    (StoredDispatch.launch_le o N p b r d) _)) _

end DyadicRank.StoredIndex
