import MathProofs.HasseJump.BagLeafManyCore
import MathProofs.HasseJump.BagLeafManyBlank

/-! # A single executable joint reconstruction for a finite family

The successors determine the projections before any supplied tree
is fitted. Every remaining copy, and every hidden branch, is then
handled by the same fold, with no recursion on the number of inputs
inside the successor calls.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many
open Finset Guide Interior Interior.Weave

variable {m n k d : ℕ} {c : Site m n} {v x y : Label m n}
  {t u w : GuideTree n} {g : Fin m → GuideTree n} {s : Fin m → Target n}

structure Armed (c : Site m n) (k : ℕ) (v : Label m n) (t : GuideTree n) where
  valid : Valid c k v
  proj : Fin m → Slot n
  reads : ∀ i, Reads (v.slot i) (proj i)
  run : ∀ g, inputs c.side c.adh k proj g → Merged c k v v.target t g

def padding (c : Site m n) (k : ℕ) : Armed c k blank (.tip ∅) :=
  ⟨blank_valid c k,fun _ => none,fun _ => .off,fun _ f => empty f⟩

def fire (h : Rule c k v x y d) (base : Keeps t (.fork v.bag u w))
    (l : Armed c k x u) (r : Armed c k y w) : Armed c k v t := by
  let p := paired v.slot l.proj r.proj
  have e : ∀ i, Reads (v.slot i) (p i) :=
    fun i => consume_spec (h.read i) (l.reads i) (r.reads i)
  let P := fun g => Merged c k v (raw c v x y d) t g
  let build (g : Fin m → GuideTree n) (f : inputs c.side c.adh k p g) : P g := by
    refine peelList (P := P) h.read l.reads r.reads ?_ ?_ (List.finRange m) g g g f
      (fun _ off => (off (by simp)).elim)
    · intro a b z fa split
      have fb : inputs c.side c.adh k l.proj b := fun i => (split i).left
      have fz : inputs c.side c.adh k r.proj z := fun i => (split i).right
      obtain ⟨_,jl⟩ := l.run b fb
      obtain ⟨_,jr⟩ := r.run z fz
      exact joinCore h (frame h.valid e fa) (frame l.valid l.reads fb)
        (frame r.valid r.reads fz) base split jl jr
    intro a b i B X Y ab bx same fa fb sm off prev
    obtain ⟨_,j⟩ := prev
    have fg := frame h.valid e fa
    exact j.extend fg (frame h.valid e fb) (h.choice fg) ab bx same (fa i).2.1 sm off
  refine ⟨h.valid,p,e,?_⟩
  intro g fg
  obtain ⟨_,j⟩ := build g fg
  exact j.raise h.raise

def Armed.supply (a : Armed c k v t) (eq : ∀ i, v.slot i = some (s i))
    (real : ∀ i, Realizes (c.side i) (c.adh i) k (s i) (g i))
    (link : ∀ i, (g i).Linked) (sub : ∀ i, (g i).names ⊆ c.side i) :
    Merged c k v v.target t g := by
  let b := fun i => fit (c.side i) (c.adh i) k (g i) (body (a.proj i))
  have lifted : ∀ i, Lift (g i) (b i) :=
    fun i => fit_lift _ _ _ _ (link i)
  have feeds : inputs c.side c.adh k a.proj b := by
    intro i
    have e := a.reads i
    rw [eq i] at e
    exact fitted e (real i) (link i) (sub i)
  obtain ⟨_,j⟩ := a.run b feeds
  have roots : rootsOf b = rootsOf g := funext fun i => (lifted i).root
  have names : namesOf b = namesOf g := funext fun i => (lifted i).names
  exact ⟨_,by rw [j.root,Label.root,roots,Label.root],
    by rw [j.names,Label.names,names,Label.names],j.linked,j.realizes,j.localKeep,
    fun i => (lifted i).keeps.trans (j.kept i)⟩

end HasseJump.Frontier.Detour.Leaf.Port.Many
