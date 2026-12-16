import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 30000
namespace C8DegreeFiveWitness

def gn (v : Fin 12) : List (Fin 12) :=
  ([[1,2,11],
    [0,5,7,9,10],
    [0,3,10],
    [2,5,7,9,11],
    [5,7,9],
    [1,3,4,6,8],
    [5,7,9],
    [1,3,4,6,8],
    [5,7,9],
    [1,3,4,6,8],
    [1,2,11],
    [0,3,10]] : List (List (Fin 12)))[v.val]!

def hn (v : Fin 12) : List (Fin 12) :=
  ([[1],
    [0,5,7,9,10],
    [3],
    [2,5,7,9,11],
    [5,7,9],
    [1,3,4,6,8],
    [5,7,9],
    [1,3,4,6,8],
    [5,7,9],
    [1,3,4,6,8],
    [1],
    [3]] : List (List (Fin 12)))[v.val]!

def G : SimpleGraph (Fin 12) where
  Adj i j := j ∈ gn i
  symm := ⟨by
    intro x y h
    revert h
    exact (show ∀ a b : Fin 12, b ∈ gn a → a ∈ gn b by decide +kernel) x y⟩
  loopless := ⟨show ∀ x : Fin 12, x ∉ gn x by decide +kernel⟩

def H : SimpleGraph (Fin 12) where
  Adj i j := j ∈ hn i
  symm := ⟨by
    intro x y h
    revert h
    exact (show ∀ a b : Fin 12, b ∈ hn a → a ∈ hn b by decide +kernel) x y⟩
  loopless := ⟨show ∀ x : Fin 12, x ∉ hn x by decide +kernel⟩

instance : DecidableRel G.Adj := fun i j => inferInstanceAs (Decidable (j ∈ gn i))
instance : DecidableRel H.Adj := fun i j => inferInstanceAs (Decidable (j ∈ hn i))

theorem sub : H ≤ G := by
  intro i j
  exact (show ∀ a b : Fin 12, b ∈ hn a → b ∈ gn a by decide +kernel) i j

theorem cap : ∀ v, G.degree v ≤ 5 := by decide +kernel
theorem exact_degree : G.degree (1 : Fin 12) = 5 := by decide +kernel
theorem ambient_edges : G.edgeFinset.card = 23 := by decide +kernel
theorem strong_card : H.edgeFinset.card = 19 := by decide +kernel
theorem pairwise_strong : ∀ a b c d : Fin 12, H.Adj a b → H.Adj c d →
    a=c ∨ a=d ∨ b=c ∨ b=d ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d := by
  decide +kernel

/-- Enumerates walks with exactly n more fresh vertices, followed by the edge back to root. -/
def reach (root : Fin 12) : Nat → Fin 12 → List (Fin 12) → Bool
  | 0, v, _ => decide (root ∈ gn v)
  | n+1, v, seen =>
    (gn v).any fun x => if x ∈ seen then false else reach root n x (x::seen)

theorem step_ok {root v x : Fin 12} {n : Nat} {seen : List (Fin 12)}
    (a : G.Adj v x) (b : x ∉ seen) (c : reach root n x (x::seen) = true) :
    reach root (n+1) v seen = true := by
  change (gn v).any (fun t => if t ∈ seen then false else reach root n t (t::seen)) = true
  exact List.any_eq_true.mpr ⟨x,a,by simpa [b] using c⟩

private theorem checked : ∀ a : Fin 12, reach a 7 a [a] = false := by
  decide +kernel

private theorem adj_next : ∀ i : Fin 8, (SimpleGraph.cycleGraph 8).Adj i (i+1) := by decide

theorem c8_free : ¬ ∃ v : Fin 12, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8 := by
  intro cyc
  obtain ⟨⟨f,hf⟩,inj⟩ := (SimpleGraph.cycleGraph_isContained_iff (by decide : 2 < 8)).mpr cyc
  have adj (i : Fin 8) := hf (adj_next i)
  have q : reach (f 0) 7 (f 0) [f 0] = true := by
    refine step_ok (x := f 1) (by simpa using adj 0) (by simp; exact (fun z => (show (1 : Fin 8) ≠ 0 by decide) (inj z))) ?_
    refine step_ok (x := f 2) (by simpa using adj 1) (by simp; exact ⟨(fun z => (show (2 : Fin 8) ≠ 1 by decide) (inj z)), (fun z => (show (2 : Fin 8) ≠ 0 by decide) (inj z))⟩) ?_
    refine step_ok (x := f 3) (by simpa using adj 2) (by simp; exact ⟨(fun z => (show (3 : Fin 8) ≠ 2 by decide) (inj z)), (fun z => (show (3 : Fin 8) ≠ 1 by decide) (inj z)), (fun z => (show (3 : Fin 8) ≠ 0 by decide) (inj z))⟩) ?_
    refine step_ok (x := f 4) (by simpa using adj 3) (by simp; exact ⟨(fun z => (show (4 : Fin 8) ≠ 3 by decide) (inj z)), (fun z => (show (4 : Fin 8) ≠ 2 by decide) (inj z)), (fun z => (show (4 : Fin 8) ≠ 1 by decide) (inj z)), (fun z => (show (4 : Fin 8) ≠ 0 by decide) (inj z))⟩) ?_
    refine step_ok (x := f 5) (by simpa using adj 4) (by simp; exact ⟨(fun z => (show (5 : Fin 8) ≠ 4 by decide) (inj z)), (fun z => (show (5 : Fin 8) ≠ 3 by decide) (inj z)), (fun z => (show (5 : Fin 8) ≠ 2 by decide) (inj z)), (fun z => (show (5 : Fin 8) ≠ 1 by decide) (inj z)), (fun z => (show (5 : Fin 8) ≠ 0 by decide) (inj z))⟩) ?_
    refine step_ok (x := f 6) (by simpa using adj 5) (by simp; exact ⟨(fun z => (show (6 : Fin 8) ≠ 5 by decide) (inj z)), (fun z => (show (6 : Fin 8) ≠ 4 by decide) (inj z)), (fun z => (show (6 : Fin 8) ≠ 3 by decide) (inj z)), (fun z => (show (6 : Fin 8) ≠ 2 by decide) (inj z)), (fun z => (show (6 : Fin 8) ≠ 1 by decide) (inj z)), (fun z => (show (6 : Fin 8) ≠ 0 by decide) (inj z))⟩) ?_
    refine step_ok (x := f 7) (by simpa using adj 6) (by simp; exact ⟨(fun z => (show (7 : Fin 8) ≠ 6 by decide) (inj z)), (fun z => (show (7 : Fin 8) ≠ 5 by decide) (inj z)), (fun z => (show (7 : Fin 8) ≠ 4 by decide) (inj z)), (fun z => (show (7 : Fin 8) ≠ 3 by decide) (inj z)), (fun z => (show (7 : Fin 8) ≠ 2 by decide) (inj z)), (fun z => (show (7 : Fin 8) ≠ 1 by decide) (inj z)), (fun z => (show (7 : Fin 8) ≠ 0 by decide) (inj z))⟩) ?_
    change decide (f 0 ∈ gn (f 7)) = true
    exact decide_eq_true (by exact adj 7)
  rw [checked (f 0)] at q
  contradiction

#print axioms sub
#print axioms cap
#print axioms exact_degree
#print axioms ambient_edges
#print axioms strong_card
#print axioms pairwise_strong
#print axioms c8_free
end C8DegreeFiveWitness


set_option maxHeartbeats 0
set_option maxRecDepth 30000
namespace C8DegreeFourWitness

def gn (v : Fin 9) : List (Fin 9) :=
  ([[1,2,4,6],
    [0,5,7,8],
    [0,3,5,7],
    [2,8],
    [0,5,7],
    [1,2,4,6],
    [0,5,7],
    [1,2,4,6],
    [1,3]] : List (List (Fin 9)))[v.val]!

def hn (v : Fin 9) : List (Fin 9) :=
  ([[1,2,4,6],
    [0,5,7,8],
    [0,3,5,7],
    [2],
    [0,5,7],
    [1,2,4,6],
    [0,5,7],
    [1,2,4,6],
    [1]] : List (List (Fin 9)))[v.val]!

def G : SimpleGraph (Fin 9) where
  Adj i j := j ∈ gn i
  symm := ⟨by
    intro x y h
    revert h
    exact (show ∀ a b : Fin 9, b ∈ gn a → a ∈ gn b by decide +kernel) x y⟩
  loopless := ⟨show ∀ x : Fin 9, x ∉ gn x by decide +kernel⟩

def H : SimpleGraph (Fin 9) where
  Adj i j := j ∈ hn i
  symm := ⟨by
    intro x y h
    revert h
    exact (show ∀ a b : Fin 9, b ∈ hn a → a ∈ hn b by decide +kernel) x y⟩
  loopless := ⟨show ∀ x : Fin 9, x ∉ hn x by decide +kernel⟩

instance : DecidableRel G.Adj := fun i j => inferInstanceAs (Decidable (j ∈ gn i))
instance : DecidableRel H.Adj := fun i j => inferInstanceAs (Decidable (j ∈ hn i))

theorem sub : H ≤ G := by
  intro i j
  exact (show ∀ a b : Fin 9, b ∈ hn a → b ∈ gn a by decide +kernel) i j

theorem cap : ∀ v, G.degree v ≤ 4 := by decide +kernel
theorem exact_degree : G.degree (0 : Fin 9) = 4 := by decide +kernel
theorem ambient_edges : G.edgeFinset.card = 15 := by decide +kernel
theorem strong_card : H.edgeFinset.card = 14 := by decide +kernel
theorem pairwise_strong : ∀ a b c d : Fin 9, H.Adj a b → H.Adj c d →
    a=c ∨ a=d ∨ b=c ∨ b=d ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d := by
  decide +kernel

/-- Enumerates walks with exactly n more fresh vertices, followed by the edge back to root. -/
def reach (root : Fin 9) : Nat → Fin 9 → List (Fin 9) → Bool
  | 0, v, _ => decide (root ∈ gn v)
  | n+1, v, seen =>
    (gn v).any fun x => if x ∈ seen then false else reach root n x (x::seen)

theorem step_ok {root v x : Fin 9} {n : Nat} {seen : List (Fin 9)}
    (a : G.Adj v x) (b : x ∉ seen) (c : reach root n x (x::seen) = true) :
    reach root (n+1) v seen = true := by
  change (gn v).any (fun t => if t ∈ seen then false else reach root n t (t::seen)) = true
  exact List.any_eq_true.mpr ⟨x,a,by simpa [b] using c⟩

private theorem checked : ∀ a : Fin 9, reach a 7 a [a] = false := by
  decide +kernel

private theorem adj_next : ∀ i : Fin 8, (SimpleGraph.cycleGraph 8).Adj i (i+1) := by decide

theorem c8_free : ¬ ∃ v : Fin 9, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8 := by
  intro cyc
  obtain ⟨⟨f,hf⟩,inj⟩ := (SimpleGraph.cycleGraph_isContained_iff (by decide : 2 < 8)).mpr cyc
  have adj (i : Fin 8) := hf (adj_next i)
  have q : reach (f 0) 7 (f 0) [f 0] = true := by
    refine step_ok (x := f 1) (by simpa using adj 0) (by simp; exact (fun z => (show (1 : Fin 8) ≠ 0 by decide) (inj z))) ?_
    refine step_ok (x := f 2) (by simpa using adj 1) (by simp; exact ⟨(fun z => (show (2 : Fin 8) ≠ 1 by decide) (inj z)), (fun z => (show (2 : Fin 8) ≠ 0 by decide) (inj z))⟩) ?_
    refine step_ok (x := f 3) (by simpa using adj 2) (by simp; exact ⟨(fun z => (show (3 : Fin 8) ≠ 2 by decide) (inj z)), (fun z => (show (3 : Fin 8) ≠ 1 by decide) (inj z)), (fun z => (show (3 : Fin 8) ≠ 0 by decide) (inj z))⟩) ?_
    refine step_ok (x := f 4) (by simpa using adj 3) (by simp; exact ⟨(fun z => (show (4 : Fin 8) ≠ 3 by decide) (inj z)), (fun z => (show (4 : Fin 8) ≠ 2 by decide) (inj z)), (fun z => (show (4 : Fin 8) ≠ 1 by decide) (inj z)), (fun z => (show (4 : Fin 8) ≠ 0 by decide) (inj z))⟩) ?_
    refine step_ok (x := f 5) (by simpa using adj 4) (by simp; exact ⟨(fun z => (show (5 : Fin 8) ≠ 4 by decide) (inj z)), (fun z => (show (5 : Fin 8) ≠ 3 by decide) (inj z)), (fun z => (show (5 : Fin 8) ≠ 2 by decide) (inj z)), (fun z => (show (5 : Fin 8) ≠ 1 by decide) (inj z)), (fun z => (show (5 : Fin 8) ≠ 0 by decide) (inj z))⟩) ?_
    refine step_ok (x := f 6) (by simpa using adj 5) (by simp; exact ⟨(fun z => (show (6 : Fin 8) ≠ 5 by decide) (inj z)), (fun z => (show (6 : Fin 8) ≠ 4 by decide) (inj z)), (fun z => (show (6 : Fin 8) ≠ 3 by decide) (inj z)), (fun z => (show (6 : Fin 8) ≠ 2 by decide) (inj z)), (fun z => (show (6 : Fin 8) ≠ 1 by decide) (inj z)), (fun z => (show (6 : Fin 8) ≠ 0 by decide) (inj z))⟩) ?_
    refine step_ok (x := f 7) (by simpa using adj 6) (by simp; exact ⟨(fun z => (show (7 : Fin 8) ≠ 6 by decide) (inj z)), (fun z => (show (7 : Fin 8) ≠ 5 by decide) (inj z)), (fun z => (show (7 : Fin 8) ≠ 4 by decide) (inj z)), (fun z => (show (7 : Fin 8) ≠ 3 by decide) (inj z)), (fun z => (show (7 : Fin 8) ≠ 2 by decide) (inj z)), (fun z => (show (7 : Fin 8) ≠ 1 by decide) (inj z)), (fun z => (show (7 : Fin 8) ≠ 0 by decide) (inj z))⟩) ?_
    change decide (f 0 ∈ gn (f 7)) = true
    exact decide_eq_true (by exact adj 7)
  rw [checked (f 0)] at q
  contradiction

#print axioms sub
#print axioms cap
#print axioms exact_degree
#print axioms ambient_edges
#print axioms strong_card
#print axioms pairwise_strong
#print axioms c8_free
end C8DegreeFourWitness


set_option maxHeartbeats 0
set_option maxRecDepth 30000
namespace C8DegreeThreeWitness

def gn (v : Fin 7) : List (Fin 7) :=
  ([[1,2,4],
    [0,3,5],
    [0,3,5],
    [1,2,6],
    [0,5,6],
    [1,2,4],
    [3,4]] : List (List (Fin 7)))[v.val]!

def hn (v : Fin 7) : List (Fin 7) :=
  ([[1,2,4],
    [0,3,5],
    [0,3,5],
    [1,2,6],
    [0,5,6],
    [1,2,4],
    [3,4]] : List (List (Fin 7)))[v.val]!

def G : SimpleGraph (Fin 7) where
  Adj i j := j ∈ gn i
  symm := ⟨by
    intro x y h
    revert h
    exact (show ∀ a b : Fin 7, b ∈ gn a → a ∈ gn b by decide +kernel) x y⟩
  loopless := ⟨show ∀ x : Fin 7, x ∉ gn x by decide +kernel⟩

def H : SimpleGraph (Fin 7) where
  Adj i j := j ∈ hn i
  symm := ⟨by
    intro x y h
    revert h
    exact (show ∀ a b : Fin 7, b ∈ hn a → a ∈ hn b by decide +kernel) x y⟩
  loopless := ⟨show ∀ x : Fin 7, x ∉ hn x by decide +kernel⟩

instance : DecidableRel G.Adj := fun i j => inferInstanceAs (Decidable (j ∈ gn i))
instance : DecidableRel H.Adj := fun i j => inferInstanceAs (Decidable (j ∈ hn i))

theorem sub : H ≤ G := by
  intro i j
  exact (show ∀ a b : Fin 7, b ∈ hn a → b ∈ gn a by decide +kernel) i j

theorem cap : ∀ v, G.degree v ≤ 3 := by decide +kernel
theorem exact_degree : G.degree (0 : Fin 7) = 3 := by decide +kernel
theorem ambient_edges : G.edgeFinset.card = 10 := by decide +kernel
theorem strong_card : H.edgeFinset.card = 10 := by decide +kernel
theorem pairwise_strong : ∀ a b c d : Fin 7, H.Adj a b → H.Adj c d →
    a=c ∨ a=d ∨ b=c ∨ b=d ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d := by
  decide +kernel

theorem c8_free : ¬ ∃ v : Fin 7, ∃ p : G.Walk v v, p.IsCycle ∧ p.length = 8 := by
  intro cyc
  obtain ⟨⟨f,hf⟩,inj⟩ := (SimpleGraph.cycleGraph_isContained_iff (by decide : 2 < 8)).mpr cyc
  have no := Fintype.card_le_of_injective f inj
  norm_num at no

#print axioms sub
#print axioms cap
#print axioms exact_degree
#print axioms ambient_edges
#print axioms strong_card
#print axioms pairwise_strong
#print axioms c8_free
end C8DegreeThreeWitness
