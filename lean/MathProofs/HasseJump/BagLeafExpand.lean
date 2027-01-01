import MathProofs.HasseJump.BagLeafFixed

/-! # Simultaneously expanding load entries and attaching branches

An extension above an already realized row is one new position, including
its own attachments. Its empty padding tip is treated exactly like any
other tip. The unrestricted table H is shared throughout the traversal.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n k i : ℕ} {G : Fin n → Fin n → Bool} {U A C : Area n}
  {g : GuideTree n} {v : Row n} {L R : Rows n} {s t u : Target n}

def pushRows (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (H : Rows n)
    (C : Area n) (i : ℕ) (L : Rows n) :=
  mount G U A H (mergeRows G U A k C i L (fixedRows G U A k H (.tip ∅ 0)))

def fullRows (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (H : Rows n) :
    Target n → Rows n
  | .tip C i => fixedRows G U A k H (.tip C i)
  | .fork C i s t =>
    let L := fullRows G U A k H s
    let R := fullRows G U A k H t
    let start := mount G U A H (mergeRows G U A k C i L R)
    rounds (pushRows G U A k H C i) start (3^U.card)

def Realizes (U A : Area n) (k : ℕ) (s : Target n) (g : GuideTree n) :=
  ∃ u, Expansion s u ∧ Fixed U A k u g

theorem Realizes.hide {h : GuideTree n} (a : Realizes U A k s g)
    (sh : Small k h) (ok : h.names ∩ A ⊆ g.bag) : Realizes U A k s (.fork g.bag g h) := by
  obtain ⟨u,e,f⟩ := a
  exact ⟨u,e,.hide f sh ok⟩

theorem real_tip (sym : ∀ x y, G x y = G y x) (C : Area n) (i : ℕ) :
    HasTrees G U (Realizes U A k (.tip C i)) (fixedRows G U A k (hidden G U k) (.tip C i)) := by
  intro v m
  obtain ⟨g,f,h⟩ := fixed_sound sym _ v m
  exact ⟨g,⟨_,.tip C i,f⟩,h⟩

theorem real_fork (sym : ∀ x y, G x y = G y x)
    (l : HasTrees G U (Realizes U A k s) L) (r : HasTrees G U (Realizes U A k t) R)
    (C : Area n) (i : ℕ) :
    HasTrees G U (Realizes U A k (.fork C i s t))
      (mount G U A (hidden G U k) (mergeRows G U A k C i L R)) := by
  refine HasTrees.hang sym ?_ (fun _ _ => Realizes.hide) _
  intro v m
  simp only [mergeRows,mem_biUnion] at m
  obtain ⟨B,h,x,hx,y,hy,c⟩ := m
  obtain ⟨a,⟨_,ea,fa⟩,ha,rfl⟩ := l x hx
  obtain ⟨b,⟨_,eb,fb⟩,hb,rfl⟩ := r y hy
  exact ⟨_,⟨_,.fork ea eb,.fork h fa fb⟩,
    (combine_iff sym (mem_powerset.mp (mem_filter.mp h).1) ha hb).mp c⟩

theorem push_sound (sym : ∀ x y, G x y = G y x)
    (l : HasTrees G U (Realizes U A k (.fork C i s t)) L) (j : ℕ) :
    HasTrees G U (Realizes U A k (.fork C i s t))
      (rounds (pushRows G U A k (hidden G U k) C i) L j) := by
  induction j with
  | zero => exact l
  | succ j ih =>
    intro v m
    rcases mem_union.mp m with old | new
    · exact ih v old
    have step : HasTrees G U (Realizes U A k (.fork C i s t))
        (pushRows G U A k (hidden G U k) C i
          (rounds (pushRows G U A k (hidden G U k) C i) L j)) := by
      refine HasTrees.hang sym ?_ (fun _ _ => Realizes.hide) _
      intro w hw
      simp only [mergeRows,mem_biUnion] at hw
      obtain ⟨B,h,x,hx,y,hy,c⟩ := hw
      obtain ⟨a,⟨_,ea,fa⟩,ha,rfl⟩ := ih x hx
      obtain ⟨b,fb,hb,rfl⟩ := fixed_sound sym (.tip ∅ 0) y hy
      exact ⟨_,⟨_,.more ea,.fork h fa fb⟩,
        (combine_iff sym (mem_powerset.mp (mem_filter.mp h).1) ha hb).mp c⟩
    exact step v new

theorem full_sound (sym : ∀ x y, G x y = G y x) (s : Target n) :
    HasTrees G U (Realizes U A k s) (fullRows G U A k (hidden G U k) s) := by
  induction s with
  | tip C i => exact real_tip sym C i
  | fork C i s t il ir => exact push_sound sym (real_fork sym il ir C i) _

theorem Expansion.full (sym : ∀ x y, G x y = G y x) (e : Expansion s u) :
    fixedRows G U A k (hidden G U k) u ⊆ fullRows G U A k (hidden G U k) s := by
  induction e with
  | tip => exact subset_rfl
  | @fork C i s t a b _ _ il ir =>
    rw [fullRows,fixedRows]
    exact (mount_mono (G := G) (U := U) (A := A) (H := hidden G U k)
      (merge_mono (C := C) (i := i) (G := G) (Z := U) (A := A) (k := k) il ir)).trans
      (rounds_start _ _ _)
  | @more C i s t a _ ih =>
    have start := real_fork sym (full_sound (U := U) (A := A) (k := k) sym s)
      (full_sound sym t) C i
    have closed := rounds_closed (push_sound sym start (3^U.card+1)).card
    rw [fixedRows]
    exact (mount_mono (G := G) (U := U) (A := A) (H := hidden G U k)
      (merge_mono (C := C) (i := i) (G := G) (Z := U) (A := A) (k := k) ih
        (subset_refl (fixedRows G U A k (hidden G U k) (.tip ∅ 0))))).trans closed

theorem mem_fullRows (sym : ∀ x y, G x y = G y x) :
    v ∈ fullRows G U A k (hidden G U k) s ↔
      ∃ g, Realizes U A k s g ∧ Valid G U g ∧ v = row g := by
  refine ⟨full_sound sym s v,?_⟩
  rintro ⟨g,⟨u,e,f⟩,h,rfl⟩
  exact e.full sym (f.complete sym h)

end HasseJump.Frontier.Detour.Leaf
