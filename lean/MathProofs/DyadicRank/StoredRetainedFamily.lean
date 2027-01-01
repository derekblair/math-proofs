import MathProofs.DyadicRank.StoredRetainedCompile
import MathProofs.DyadicRank.StoredBodyChain

/-! Measure the generated tapes to size one bank. No real-valued
exponent or supplied bound on the rank enters this allocation. -/
noncomputable section
namespace DyadicRank.StoredRetained.Input
open StoredBit StoredLift
open Batch (bits lt_two_pow)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {s : Shape} (x : Input s.n) {r q : ℕ}

def selected (q : ℕ) : StoredJet.Program (s.n+s.n) s.p :=
  if h : q.Prime then
    letI : Fact q.Prime := ⟨h⟩
    x.compile s.p s.digits q
  else ⟨0,[]⟩

def request (q : ℕ) := Lower.plan q x.a (x.selected (s := s) q)

def family : Family s :=
  ⟨x.a,fun q => (x.request (s := s) q).body,fun q => (x.request (s := s) q).out⟩

theorem family_at (q : ℕ) [Fact q.Prime] :
    instanceAt (x.family (s := s)) q = Lower.plan q x.a (x.compile s.p s.digits q) := by
  simp only [instanceAt,family,request,selected,dite_eq_left (Fact.out : q.Prime)]
  rfl

def extent (q : ℕ) :=
  let c := instanceAt (x.family (s := s)) q
  Stream.cursor (c.body ++ blank c)

def reserve := (s.screened.map (x.extent (s := s))).foldr max 0

def word := max s.digits (bits (x.reserve (s := s)))

def allocate : Bank :=
  Array.replicate (x.reserve (s := s)*x.word (s := s)) 0

theorem measured (hq : q ∈ s.screened) : x.extent (s := s) q ≤ x.reserve (s := s) := by
  have aux (a : ℕ) (ys : List ℕ) (ha : a ∈ ys) : a ≤ ys.foldr max 0 := by
    induction ys with
    | nil => simp at ha
    | cons y ys ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp ha with rfl|hm
      · exact le_max_left ..
      · exact (ih hm).trans (le_max_right ..)
  exact aux _ _ (List.mem_map.mpr ⟨q,hq,rfl⟩)

theorem odd [Fact q.Prime] (hg : q.Coprime 2) : (16 : ZMod q) ≠ 0 := by
  have hn : ((2 : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact (Fact.out : q.Prime).coprime_iff_not_dvd.mp hg
  rw [show (16 : ZMod q) = ((2 : ℕ) : ZMod q)^4 by norm_num]
  exact pow_ne_zero _ hn

theorem extent_le (h : x.Valid r s.digits) (hp : 3 ≤ s.p) (hq : q ∈ s.screened) :
    x.extent (s := s) q ≤ x.capacity r s.p s.digits := by
  obtain ⟨ha,hg,hb⟩ := s.screened_fit hq
  letI : Fact q.Prime := ⟨ha⟩
  rw [extent,x.family_at]
  exact (x.compile_spec h hp hb.le (odd hg) (fun _ => 0)).2.2.2.2.2

theorem reserve_le (h : x.Valid r s.digits) (hp : 3 ≤ s.p) :
    x.reserve (s := s) ≤ x.capacity r s.p s.digits := by
  have aux (qs : List ℕ) (hs : ∀ q ∈ qs, q ∈ s.screened) :
      (qs.map (x.extent (s := s))).foldr max 0 ≤ x.capacity r s.p s.digits := by
    induction qs with
    | nil => exact Nat.zero_le _
    | cons q qs ih =>
      exact max_le (x.extent_le h hp (hs q List.mem_cons_self))
        (ih fun i hi => hs i (List.mem_cons_of_mem q hi))
  exact aux _ fun _ hu => hu

end DyadicRank.StoredRetained.Input
