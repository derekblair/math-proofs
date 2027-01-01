import MathProofs.HasseJump.BagLeafTwoSides
import MathProofs.HasseJump.BagLeafSmallWitness

/-! # Complementary queries using the two small-bag directories

Each surviving pair admits independent backtracking, with an explicit
bound on the size of a joint witness made from the returned trees.
The code returns the two receipts. The final combination is existential.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port
open Finset Guide Direction

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {L R A U : Area n}
  {s t : Target n} {p q : Receipt n}

def hits (G : Fin n → Fin n → Bool) (L R : Area n) (k : ℕ) :=
  let A := L ∩ R
  let l := oracle G L k
  let r := oracle G R k
  (probes A k).filter fun z =>
    solve G L A k l z.1 ≠ ∅ ∧ solve G R A k r z.2 ≠ ∅

theorem mem_hits (sym : ∀ x y, G x y = G y x) :
    (s,t) ∈ hits G L R k ↔ (s,t) ∈ probes (L ∩ R) k ∧
      (roots G L (L ∩ R) k s).Nonempty ∧ (roots G R (L ∩ R) k t).Nonempty := by
  simp only [hits,mem_filter,solve_eq sym (oracle_correct sym),nonempty_iff_ne_empty]

theorem hits_iff (sym : ∀ x y, G x y = G y x) :
    (hits G L R k).Nonempty ↔ (jointRoots G L R k).Nonempty := by
  constructor
  · rintro ⟨⟨s,t⟩,m⟩
    obtain ⟨pair,⟨X,a⟩,⟨Y,b⟩⟩ := (mem_hits sym).mp m
    exact ⟨X ∪ Y,mem_biUnion.mpr ⟨(s,t),pair,mem_biUnion.mpr
      ⟨X,a,mem_image.mpr ⟨Y,b,rfl⟩⟩⟩⟩
  rintro ⟨B,m⟩
  obtain ⟨⟨s,t⟩,pair,h⟩ := mem_biUnion.mp m
  obtain ⟨X,a,q⟩ := mem_biUnion.mp h
  obtain ⟨Y,b,_⟩ := mem_image.mp q
  exact ⟨(s,t),(mem_hits sym).mpr ⟨pair,⟨X,a⟩,⟨Y,b⟩⟩⟩

def test (G : Fin n → Fin n → Bool) (L R : Area n) (k : ℕ) :=
  decide (hits G L R k ≠ ∅)

theorem test_iff (sym : ∀ x y, G x y = G y x) (cut : Split G L R) (all : L ∪ R = univ) :
    test G L R k = true ↔ TreewidthLE (fun x y => G x y = true) k := by
  rw [test,decide_eq_true_eq,← nonempty_iff_ne_empty,hits_iff sym,joint_width sym cut all]

def receipts (G : Fin n → Fin n → Bool) (L R : Area n) (k : ℕ) (s t : Target n) := do
  let p ← smallWitness G L (L ∩ R) k s
  let q ← smallWitness G R (L ∩ R) k t
  return (p,q)

theorem receipts_iff :
    receipts G L R k s t = some (p,q) ↔
      smallWitness G L (L ∩ R) k s = some p ∧ smallWitness G R (L ∩ R) k t = some q := by
  simp [receipts,Option.bind_eq_some_iff]

theorem read_hit (sym : ∀ x y, G x y = G y x) (m : (s,t) ∈ hits G L R k) :
    ∃ p q, receipts G L R k s t = some (p,q) := by
  obtain ⟨_,l,r⟩ := (mem_hits sym).mp m
  rw [← directional_eq sym,← smallWitness_iff sym] at l r
  obtain ⟨p,hp⟩ := l
  obtain ⟨q,hq⟩ := r
  exact ⟨p,q,receipts_iff.mpr ⟨hp,hq⟩⟩

theorem positions_eq (s : Target n) : positions s = volume s := by
  induction s with
  | tip => rfl
  | fork _ _ _ _ l r => rw [positions,volume,l,r]

def limit (U A : Area n) (k : ℕ) :=
  Shape.budget A * (2*(k+1)+1) * (budget U A k + 1) * (2*U.card+3) + (U.card+1)

theorem receipt_spec (sym : ∀ x y, G x y = G y x)
    (h : smallWitness G U A k s = some p) (cap : volume s ≤ Shape.budget A * (2*(k+1)+1)) :
    Realizes U A k s p.tree ∧ p.tree.Linked ∧ p.tree.names = U ∧ p.tree.Covers G ∧
      forks p.tree ≤ limit U A k := by
  obtain ⟨⟨e,f,_,d,l,u,c,_⟩,cost⟩ := smallWitness_some sym h
  rw [allowance,positions_eq] at cost
  exact ⟨⟨_,e,fixed_iff.mpr ⟨_,f,d⟩⟩,l,u,c,cost.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cap)) _)⟩

theorem read_result (sym : ∀ x y, G x y = G y x) (cut : Split G L R)
    (m : (s,t) ∈ probes (L ∩ R) k) (h : receipts G L R k s t = some (p,q)) :
    ∃ z : GuideTree n, z.Linked ∧ z.names = L ∪ R ∧ z.Covers G ∧ Small k z ∧
      z.bag = p.tree.bag ∪ q.tree.bag ∧ Keeps p.tree z ∧ Keeps q.tree z ∧
      forks z + volume s ≤ limit L (L ∩ R) k + limit R (L ∩ R) k := by
  obtain ⟨a,b⟩ := receipts_iff.mp h
  obtain ⟨eq,cap⟩ := probes_volume m
  obtain ⟨_,_,dual⟩ := mem_probes.mp m
  obtain ⟨fl,l,nl,cl,wl⟩ := receipt_spec sym a cap
  obtain ⟨fr,r,nr,cr,wr⟩ := receipt_spec sym b (eq.symm.le.trans cap)
  obtain ⟨z,root,names,link,sm,x,y,size⟩ := dual.mate.synchronize fl fr l r (by rw [nl,nr])
  exact ⟨z,link,by rw [names,nl,nr],join_cover cut nl cl nr cr names x y,sm,root,x,y,
    size.trans (Nat.add_le_add wl wr)⟩

end HasseJump.Frontier.Detour.Leaf.Port
