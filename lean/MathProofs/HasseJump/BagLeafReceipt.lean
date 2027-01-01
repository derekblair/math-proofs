import MathProofs.HasseJump.BagLeafBranches
import MathProofs.HasseJump.BagLeafCompare

/-! # Recovering the expanded target, retained tree and full tree together

An attachment changes only the full tree. Its predecessor search must
check equality with the left root as well as the boundary condition.
A repetition changes all three coordinates.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

structure Receipt (n : ℕ) where
  expanded : Target n
  retained : GuideTree n
  tree : GuideTree n

namespace Receipt

variable {n k i : ℕ} {G : Fin n → Fin n → Bool} {U A C : Area n}
  {s t : Target n} {L R : Rows n} {T S : Book n (Receipt n)}
  {H : Book n (GuideTree n)} {v : Row n} {p : Receipt n}

def Good (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (s : Target n)
    (v : Row n) (p : Receipt n) : Prop :=
  Expansion s p.expanded ∧ Fits U A k p.expanded p.retained ∧
    Grafts A k p.retained p.tree ∧ Valid G U p.tree ∧ v = row p.tree

theorem Good.small (h : Good G U A k s v p) : Small k p.tree :=
  (fixed_iff.mpr ⟨_,h.2.1,h.2.2.1⟩).small

def attach (B : Area n) (p : Receipt n) (h : GuideTree n) : Receipt n :=
  {p with tree := .fork B p.tree h}

def add (G : Fin n → Fin n → Bool) (U A : Area n) (H : Book n (GuideTree n))
    (T : Book n (Receipt n)) :=
  Book.pair G U (fun L R => hang G U A R L) T H
    (fun B x y => decide (x.1 = B ∧ y.2 ∩ A ⊆ B)) attach

theorem add_spec (sym : ∀ x y, G x y = G y x)
    (h : H.Records (hidden G U k) (Branch G U k))
    (t : T.Records L (Good G U A k s)) :
    (add G U A H T).Records (hang G U A (hidden G U k) L) (Good G U A k s) := by
  unfold add
  refine Book.Records.pair t h ?_ ?_
  · intro v m
    simp only [hang,mem_biUnion,mem_filter] at m
    obtain ⟨a,ha,b,⟨hb,ok⟩,c⟩ := m
    refine ⟨a,ha,b,hb,?_,?_⟩
    · rw [Book.combine_bag c]
      exact decide_eq_true ⟨rfl,ok⟩
    rwa [Book.combine_bag c]
  intro v _ x y l r hl hr eq c
  obtain ⟨e,f,d,vl,rfl⟩ := hl
  obtain ⟨w,vr,rfl⟩ := hr
  obtain ⟨same,ok⟩ := of_decide_eq_true eq
  change l.tree.bag = v.1 at same
  rw [← same] at ok c ⊢
  exact ⟨e,f,.hide d w ok,(combine_iff sym (l.tree.bag_subset_names.trans vl.1) vl vr).mp c⟩

def mounted (G : Fin n → Fin n → Bool) (U A : Area n) (H : Book n (GuideTree n))
    (T : Book n (Receipt n)) :=
  Book.run (add G U A H) T (3^U.card)

theorem mounted_spec (sym : ∀ x y, G x y = G y x)
    (h : H.Records (hidden G U k) (Branch G U k))
    (t : T.Records L (Good G U A k s)) :
    (mounted G U A H T).Records (mount G U A (hidden G U k) L) (Good G U A k s) :=
  Book.Records.run t (fun j => add_spec sym h j) _

def start (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (C : Area n) (i : ℕ) :
    Book n (Receipt n) :=
  ⟨table G U A k (.tip C i),fun v => ⟨.tip C i,.tip v.1,.tip v.1⟩⟩

theorem start_spec :
    (start G U A k C i).Records (table G U A k (.tip C i)) (Good G U A k (.tip C i)) := by
  refine ⟨rfl,?_⟩
  intro v m
  rw [table] at m
  obtain ⟨B,h,rfl⟩ := mem_image.mp m
  exact ⟨.tip C i,.tip h,.tip B,Valid.tip (mem_powerset.mp (mem_filter.mp h).1),rfl⟩

def join (C : Area n) (i : ℕ) (B : Area n) (l r : Receipt n) : Receipt n :=
  ⟨.fork C i l.expanded r.expanded,.fork B l.retained r.retained,.fork B l.tree r.tree⟩

def merge (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (C : Area n) (i : ℕ)
    (T S : Book n (Receipt n)) :=
  Book.pair G U (mergeRows G U A k C i) T S (fun _ _ _ => true) (join C i)

/-- The same merge builds the first fork or an additional copy. -/
theorem merge_spec {u : Target n} (sym : ∀ x y, G x y = G y x)
    (l : T.Records L (Good G U A k s)) (r : S.Records R (Good G U A k t))
    (lift : ∀ {a b}, Expansion s a → Expansion t b → Expansion u (.fork C i a b)) :
    (merge G U A k C i T S).Records (mergeRows G U A k C i L R) (Good G U A k u) := by
  unfold merge
  refine Book.Records.pair l r ?_ ?_
  · intro v m
    simp only [mergeRows,mem_biUnion] at m
    obtain ⟨B,_,a,ha,b,hb,c⟩ := m
    exact ⟨a,ha,b,hb,rfl,by rwa [Book.combine_bag c]⟩
  intro v m x y a b ha hb _ c
  obtain ⟨ea,fa,da,va,rfl⟩ := ha
  obtain ⟨eb,fb,db,vb,rfl⟩ := hb
  have h : v.1 ∈ choices U A k C i := by
    simp only [mergeRows,mem_biUnion] at m
    obtain ⟨B,h,_,_,_,_,j⟩ := m
    rwa [Book.combine_bag j]
  exact ⟨lift ea eb,.fork h fa fb,.fork da db,
    (combine_iff sym (mem_powerset.mp (mem_filter.mp h).1) va vb).mp c⟩

end Receipt
end HasseJump.Frontier.Detour.Leaf
