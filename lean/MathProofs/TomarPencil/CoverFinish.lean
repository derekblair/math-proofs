import MathProofs.TomarPencil.CoverChoice

/-! Leaf witnesses for the partition tree. The two masks are selected
transversals and spreads still available. A pair must be uncovered in
both masks. A nine-row witness must also account for spreads wholly
contained in those rows. -/
namespace TomarPencil.Uniform.Cover
open Finset
namespace Catalog

def clique (B : Board) : List ℕ → Bool
  | [] => true
  | i::l => decide (i < 81) &&
    l.all (fun j => i != j && (B.S.foot i &&& B.S.foot j == 0)) && clique B l

def twice (F : Index) (v i j : ℕ) := v &&& F.atRow i &&& F.atRow j

def reject (C : Catalog) (v w tag : ℕ) : Bool :=
  if tag < 65536 then
    let i := tag % 256
    let j := tag / 256
    decide (i < 129) && decide (j < 129) && i != j &&
    (C.B.S.foot i &&& C.B.S.foot j == 0) &&
    (decide (81 ≤ i) || decide (81 ≤ j) || twice C.trans v i j == 0) &&
    (twice C.free w i j == 0)
  else
    let l := C.X.row (tag-65536)
    clique C.B l &&
    (v &&& overlap C.trans.atRow l == 0) &&
    (w &&& overlap C.free.atRow l &&&
      collect C.free.atRow ((List.range 81).filter fun x => !l.contains x) == 0)

def scan (C : Catalog) : Run where
  advance j v := v ||| unit j
  update j w := cut w (overlap C.free.atRow (C.X.row j))
  finish := C.reject

variable {C : Catalog} {P : Choice C.B} {A D : Bag} {i j k v w tag : ℕ}

theorem clique_ok {B : Board} {l : List ℕ} (h : clique B l = true) :
    l.Nodup ∧ (∀ i ∈ l, i < 81) ∧
    ∀ i ∈ l, ∀ j ∈ l, i ≠ j → B.S.foot i &&& B.S.foot j = 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [clique,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    have u := ih h.2
    have z j a := Eq.mp (Bool.and_eq_true _ _) (h.1.2 j a)
    refine ⟨List.nodup_cons.mpr ⟨fun e => (bne_iff_ne.mp (z x e).1) rfl,u.1⟩,?_,?_⟩
    · intro i a
      rcases List.mem_cons.mp a with rfl|a
      · exact h.1.1
      exact u.2.1 _ a
    intro i a j b d
    rcases List.mem_cons.mp a with rfl|ha
    · exact beq_iff_eq.mp (z j ((List.mem_cons.mp b).resolve_left d.symm)).2
    rcases List.mem_cons.mp b with rfl|hb
    · rw [Nat.and_comm]; exact beq_iff_eq.mp (z i ha).2
    exact u.2.2 i ha j hb d

theorem twin_pair (h : Twin A {i,j}) : i ∈ A ∧ j ∈ A := by
  obtain ⟨x,a,y,b,n,r,s⟩ := h
  simp only [mem_insert,mem_singleton] at r s
  rcases r with rfl|rfl <;> rcases s with rfl|rfl <;> simp_all

theorem request_pair {B : Board} (a : i < 129) (b : j < 129) (n : i ≠ j)
    (d : B.S.foot i &&& B.S.foot j = 0) : Request B {i,j} := by
  refine ⟨.inl (by simp [n]),by simp [a,b],?_⟩
  intro x u y r e
  simp only [mem_insert,mem_singleton] at u r
  rcases u with rfl|rfl <;> rcases r with rfl|rfl
  · contradiction
  · exact d
  · rw [Nat.and_comm]; exact d
  contradiction

theorem twice_ne {F : Index} (m : v.testBit k = true)
    (a : (F.atRow i).testBit k = true) (b : (F.atRow j).testBit k = true) :
    twice F v i j ≠ 0 := by
  intro h
  exact disjoint_bit h (by rw [Nat.testBit_and,m,a]; rfl) b

namespace Assignment
variable (g : Assignment (C := C) P)

def Holds (R : Bag) (v w : ℕ) :=
  (∀ j ∈ g.chosen, j ∉ R → v.testBit j = true) ∧
  ∀ A : Bag, (∀ e, ¬ Twin (P.fiber e) A) → ∀ k < C.free.width,
    (∀ i < 129, (C.free.atRow i).testBit k = true ↔ i ∈ A) → w.testBit k = true

theorem init : g.Holds g.chosen 0 (low C.free.width) :=
  ⟨fun _ h a => (a h).elim,fun _ _ _ h _ => low_bit.mpr h⟩

theorem step (c : Sound C) (R) (sub : R ⊆ g.chosen) (i) (a : i ∈ R) (v w)
    (h : g.Holds R v w) : g.Holds (R.erase i) (C.scan.advance i v) (C.scan.update i w) := by
  constructor
  · intro j u r
    rw [scan,Nat.testBit_or,Bool.or_eq_true,unit_bit]
    by_cases d : j = i
    · exact .inr d.symm
    exact .inl (h.1 _ u (fun p => r (mem_erase.mpr ⟨d,p⟩)))
  intro A n k b q
  refine cut_bit.mpr ⟨h.2 _ n k b q,Bool.eq_false_iff.mpr ?_⟩
  obtain ⟨e,_,rfl⟩ := mem_image.mp (sub a)
  intro t
  obtain ⟨x,f,y,r,d,s,u⟩ := overlap_pair (g.nodup c e) t
  have fx := (g.members c e x).mp f
  have fy := (g.members c e y).mp r
  have lt (z) (p : z ∈ P.fiber e) : z < 129 :=
    lt_trans (show z < 81 from (P.exact e).1 _ p) (by decide)
  exact n e ⟨x,fx,y,fy,d,(q _ (lt _ fx)).mp s,(q _ (lt _ fy)).mp u⟩

end Assignment
end Catalog
end TomarPencil.Uniform.Cover
