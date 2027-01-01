import MathProofs.Erdos151.Graph

/-! The 60-vertex witness of Nagda, Raghavan and Thakurta (arXiv:2603.09172).
The matrix below uses bit 60*i+j for entry (i,j), in the original order.
Source: google-research/google-research, ramsey_number_bounds/improved_bounds/
R(3, 13) >= 61.txt, blob 679cfa6be993281e74844c2e0fd82d9b2e1cfd0d.

The independent-set certificate splits on membership of a vertex. A leaf
covers the remaining vertices by singletons or edges. The checker never
needs a maximal matching or any property of the pivot choice. -/
open Finset
namespace Erdos151.Witness60

abbrev Point := Fin 60

def matrix : ℕ :=
  0x8012004801294a3c00480120048014129002400900a4415801200480120c0a40090024009042020048012005c0529480000000a1328480120048012094a4000200012910a5200480120842a429002400900210024009002400f3284a4009002400094a5200480120004b529000400080a2429480120040001294a4009002404294a5200480000804a52900240010002529480120048420294a4009000400094a5200480120004a52900240091002529480120040801294a4009002040094a5200080130004a52900240009002529480120004101294a400120a040094a5200400012004a52900240401002529480080804801294a4001000240094a5200484080004a52900840009002529480120004801294a4009100240094a5200408012004a52900204009002529480130004801294a4000900240094a5200041012004a52900a04009002529400012004801294a4040100200094a5208048012004a5210002400900252948c000004001294a4000900240094a5200048012004a5299080000800252942a420001200094a8400900240094a1328000080004a520d00240090025208490120048012802450090024009008130048012004a0429002400900240

def row (x : Point) : ℕ := (matrix >>> (60*x.val)) % 2^60

def edge (x y : Point) : Bool := (row x).testBit y.val

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem simple : (∀ x, edge x x = false) ∧ (∀ x y, edge x y = edge y x) := by
  decide +kernel

theorem adjacent_disjoint : ∀ x y, edge x y = true → row x &&& row y = 0 := by
  decide +kernel

def graph : SimpleGraph Point where
  Adj x y := edge x y = true
  symm := ⟨fun x y h => (simple.2 x y).symm.trans h⟩
  loopless := ⟨fun x h => Bool.noConfusion ((simple.1 x).symm.trans h)⟩

theorem triangle_free : TriangleFreeOn graph univ := by
  intro x y z _ _ _ xy xz yz
  have h := congrArg (fun n : ℕ => n.testBit z.val) (adjacent_disjoint x y xy)
  change (row x).testBit z.val = true at xz
  change (row y).testBit z.val = true at yz
  simp [Nat.testBit_and,xz,yz] at h

def bit (x : Point) : ℕ := 2^x.val

def Avoids (s : ℕ) (I : Finset Point) : Prop :=
  ∀ x ∈ I, s.testBit x.val ≠ true

def Cap (s k : ℕ) : Prop :=
  ∀ I : Finset Point, Avoids s I → Independent graph I → I.card ≤ k

variable {s k p : ℕ} {I : Finset Point} {x y : Point}

theorem Avoids.skip (a : Avoids s I) (out : x ∉ I) : Avoids (s ||| bit x) I := by
  intro v i
  have ne : x.val ≠ v.val := fun eq => out ((Fin.ext eq : x = v).symm ▸ i)
  intro e
  rw [Nat.testBit_or,Bool.or_eq_true,bit,Nat.testBit_two_pow,decide_eq_true_eq] at e
  exact e.elim (a v i) ne

theorem Avoids.erase (a : Avoids s I) (x : Point) : Avoids s (I.erase x) :=
  fun _ i => a _ (mem_erase.mp i).2

theorem fork_cap (x : Point) (hn : 0 < k)
    (left : Cap (s ||| bit x) k)
    (right : Cap ((s ||| bit x) ||| row x) (k-1)) : Cap s k := by
  intro I a ind
  by_cases m : x ∈ I
  · have avoid : Avoids ((s ||| bit x) ||| row x) (I.erase x) := by
      intro v i e
      rw [Nat.testBit_or,Bool.or_eq_true] at e
      exact e.elim (((a.erase x).skip (notMem_erase _ _)) v i)
        (ind m (mem_erase.mp i).2)
    have h := right _ avoid (fun _ _ i j => ind (mem_erase.mp i).2 (mem_erase.mp j).2)
    rw [card_erase_of_mem m] at h
    omega
  exact left I (a.skip m) ind

theorem pair_cap (e : x = y ∨ graph.Adj x y)
    (rest : Cap ((s ||| bit x) ||| bit y) k) : Cap s (k+1) := by
  intro I a ind
  by_cases m : x ∈ I
  · have out : y ∉ I.erase x := by
      intro i
      obtain ⟨ne,j⟩ := mem_erase.mp i
      exact e.elim (fun eq => ne eq.symm) (ind m j)
    have h := rest _ (((a.erase x).skip (notMem_erase _ _)).skip out)
      (fun _ _ i j => ind (mem_erase.mp i).2 (mem_erase.mp j).2)
    rw [card_erase_of_mem m] at h
    omega
  have h := rest _ (((a.skip m).erase y).skip (notMem_erase _ _))
    (fun _ _ i j => ind (mem_erase.mp i).2 (mem_erase.mp j).2)
  by_cases n : y ∈ I
  · rw [card_erase_of_mem n] at h
    omega
  rw [erase_eq_of_notMem n] at h
  omega

/-- Two base-60 digits per pair. Zero padding repeats the singleton 0. -/
def point (p : ℕ) : Point := ⟨p % 60,Nat.mod_lt _ (by decide)⟩

def cover : ℕ → ℕ → ℕ → Bool
  | 0, s, _ => s == 2^60-1
  | k+1, s, p =>
    let x := point p
    let y := point (p / 60)
    (decide (x = y) || edge x y) &&
      cover k ((s ||| bit x) ||| bit y) (p / 3600)

theorem full : ∀ x : Point, ((2^60-1 : ℕ).testBit x.val) = true := by decide +kernel

theorem cover_sound (ok : cover k s p = true) : Cap s k := by
  induction k generalizing s p with
  | zero =>
    rw [cover] at ok
    have eq : s = 2^60-1 := eq_of_beq ok
    intro I a _
    subst s
    have empty : I = ∅ := eq_empty_iff_forall_notMem.mpr (fun x i => a x i (full x))
    simp [empty]
  | succ k ih =>
    rw [cover] at ok
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    exact pair_cap (x := point p) (y := point (p / 60)) ok.1 (ih ok.2)

inductive Tree where
  | leaf (pairs : ℕ)
  | fork (pivot : Point) (left right : Tree)

def Tree.check : Tree → ℕ → ℕ → Bool
  | .leaf p, s, k => cover k s p
  | .fork x l r, s, k => decide (0 < k) && l.check (s ||| bit x) k &&
      r.check ((s ||| bit x) ||| row x) (k-1)

theorem Tree.sound (t : Tree) (ok : t.check s k = true) : Cap s k := by
  induction t generalizing s k with
  | leaf p => exact cover_sound (p := p) ok
  | fork x l r ih jh =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact fork_cap x ok.1.1 (ih ok.1.2) (jh ok.2)

theorem order_of_cap {V : Type*} [Fintype V] (cap : Cap 0 12) (h : Forces V 13) :
    61 ≤ Fintype.card V := by
  by_contra! small
  obtain ⟨f⟩ : Nonempty (V ↪ Point) :=
    Function.Embedding.nonempty_of_card_le (by
      change Fintype.card V ≤ Fintype.card (Fin 60)
      rw [Fintype.card_fin]
      omega)
  let A : SimpleGraph V := {
    Adj x y := graph.Adj (f x) (f y)
    symm := ⟨fun _ _ e => SimpleGraph.Adj.symm e⟩
    loopless := ⟨fun _ e => e.ne rfl⟩ }
  have tf : TriangleFreeOn A univ := by
    intro x y z _ _ _
    exact triangle_free (mem_univ (f x)) (mem_univ (f y)) (mem_univ (f z))
  obtain ⟨I,n,ind⟩ := h A tf
  have image_ind : Independent graph (I.image f) := by
    intro u v i j
    obtain ⟨x,m,rfl⟩ := mem_image.mp i
    obtain ⟨y,t,rfl⟩ := mem_image.mp j
    exact ind m t
  have le := cap _ (by simp [Avoids]) image_ind
  rw [card_image_of_injective _ f.injective] at le
  omega

end Erdos151.Witness60
