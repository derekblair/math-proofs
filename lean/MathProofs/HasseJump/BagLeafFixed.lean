import MathProofs.HasseJump.BagLeafMount

/-! # Full leaf witnesses on a fixed expansion

A witness includes its hidden branches. At each retained position build
the ordinary tip or fork rows first, then saturate under attachment.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n k i : ℕ} {G : Fin n → Fin n → Bool} {U A C : Area n}
  {g : GuideTree n} {v : Row n} {L R : Rows n} {s t : Target n}

inductive Fixed (U A : Area n) (k : ℕ) : Target n → GuideTree n → Prop where
  | tip {B C i} : B ∈ choices U A k C i → Fixed U A k (.tip C i) (.tip B)
  | fork {B C i s t l r} : B ∈ choices U A k C i → Fixed U A k s l → Fixed U A k t r →
      Fixed U A k (.fork C i s t) (.fork B l r)
  | hide {s g h} : Fixed U A k s g → Small k h → h.names ∩ A ⊆ g.bag →
      Fixed U A k s (.fork g.bag g h)

theorem Fixed.small (a : Fixed U A k s g) : Small k g := by
  induction a with
  | tip m => exact small_tip.mpr (mem_filter.mp m).2.2.2
  | fork m _ _ il ir => exact small_fork.mpr ⟨(mem_filter.mp m).2.2.2,il,ir⟩
  | @hide _ g h _ sh _ ih =>
    exact small_fork.mpr ⟨ih g.bag (by cases g <;> simp [GuideTree.bag,GuideTree.bags]),ih,sh⟩

def fixedRows (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (H : Rows n) :
    Target n → Rows n
  | .tip C i => mount G U A H (table G U A k (.tip C i))
  | .fork C i s t =>
    let L := fixedRows G U A k H s
    let R := fixedRows G U A k H t
    mount G U A H (mergeRows G U A k C i L R)

theorem tip_trees (C : Area n) (i : ℕ) :
    HasTrees G U (Fixed U A k (.tip C i)) (table G U A k (.tip C i)) := by
  intro v m
  rw [table] at m
  obtain ⟨B,h,rfl⟩ := mem_image.mp m
  exact ⟨_,.tip h,Valid.tip (mem_powerset.mp (mem_filter.mp h).1),rfl⟩

theorem fork_trees (sym : ∀ x y, G x y = G y x)
    (l : HasTrees G U (Fixed U A k s) L) (r : HasTrees G U (Fixed U A k t) R)
    (C : Area n) (i : ℕ) :
    HasTrees G U (Fixed U A k (.fork C i s t)) (mergeRows G U A k C i L R) := by
  intro v m
  simp only [mergeRows,mem_biUnion] at m
  obtain ⟨B,h,x,hx,y,hy,c⟩ := m
  obtain ⟨a,fa,ha,rfl⟩ := l x hx
  obtain ⟨b,fb,hb,rfl⟩ := r y hy
  exact ⟨_,.fork h fa fb,(combine_iff sym (mem_powerset.mp (mem_filter.mp h).1) ha hb).mp c⟩

theorem fixed_sound (sym : ∀ x y, G x y = G y x) (s : Target n) :
    HasTrees G U (Fixed U A k s) (fixedRows G U A k (hidden G U k) s) := by
  induction s with
  | tip C i =>
    exact (tip_trees C i).hang sym (fun _ _ => Fixed.hide) _
  | fork C i s t il ir =>
    exact (fork_trees sym il ir C i).hang sym (fun _ _ => Fixed.hide) _

theorem fixed_hide (sym : ∀ x y, G x y = G y x) {h : GuideTree n}
    (m : row g ∈ fixedRows G U A k (hidden G U k) s)
    (sh : Small k h) (ok : h.names ∩ A ⊆ g.bag) (v : Valid G U (.fork g.bag g h)) :
    row (.fork g.bag g h) ∈ fixedRows G U A k (hidden G U k) s := by
  cases s with
  | tip C i => exact mount_add sym (tip_trees C i) m sh ok v
  | fork C i s t =>
    exact mount_add sym (fork_trees sym (fixed_sound sym s) (fixed_sound sym t) C i) m sh ok v

theorem Fixed.complete (sym : ∀ x y, G x y = G y x) (a : Fixed U A k s g)
    (h : Valid G U g) : row g ∈ fixedRows G U A k (hidden G U k) s := by
  induction a with
  | tip m =>
    rw [fixedRows]
    apply mount_start
    rw [table]
    exact mem_image.mpr ⟨_,m,rfl⟩
  | fork m _ _ il ir =>
    obtain ⟨hl,hr,c⟩ := h.children sym
    rw [fixedRows]
    apply mount_start
    exact mem_biUnion.mpr ⟨_,m,mem_biUnion.mpr ⟨_,il hl,mem_biUnion.mpr ⟨_,ir hr,c⟩⟩⟩
  | hide _ sh ok ih =>
    exact fixed_hide sym (ih (h.children sym).1) sh ok h

theorem mem_fixedRows (sym : ∀ x y, G x y = G y x) :
    v ∈ fixedRows G U A k (hidden G U k) s ↔
      ∃ g, Fixed U A k s g ∧ Valid G U g ∧ v = row g := by
  refine ⟨fixed_sound sym s v,?_⟩
  rintro ⟨g,f,h,rfl⟩
  exact f.complete sym h

end HasseJump.Frontier.Detour.Leaf
