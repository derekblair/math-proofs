import Mathlib

namespace AgrawalIV1.JointCover

structure Box where
  rl : ℚ
  rh : ℚ
  sl : ℚ
  sh : ℚ
deriving Repr

def Box.Mem (b : Box) (r s : ℝ) : Prop :=
  (b.rl:ℝ) ≤ r ∧ r ≤ (b.rh:ℝ) ∧ (b.sl:ℝ) ≤ s ∧ s ≤ (b.sh:ℝ)

def Box.rmid (b : Box) : ℚ := (b.rl+b.rh)/2
def Box.smid (b : Box) : ℚ := (b.sl+b.sh)/2
def Box.rleft (b : Box) : Box := { b with rh := b.rmid }
def Box.rright (b : Box) : Box := { b with rl := b.rmid }
def Box.sleft (b : Box) : Box := { b with sh := b.smid }
def Box.sright (b : Box) : Box := { b with sl := b.smid }

inductive Tree
  | leaf
  | splitR (left right : Tree)
  | splitS (left right : Tree)

def check (leafCheck : Box → Bool) (b : Box) : Tree → Bool
  | .leaf => decide (b.sh < b.rl) || leafCheck b
  | .splitR t u => check leafCheck b.rleft t && check leafCheck b.rright u
  | .splitS t u => check leafCheck b.sleft t && check leafCheck b.sright u

theorem sound {leafCheck : Box → Bool} {F : ℝ → ℝ → Prop}
    (hleaf : ∀ b r s, leafCheck b = true → b.Mem r s → r ≤ s → F r s)
    (t : Tree) (b : Box) (hc : check leafCheck b t = true)
    (r s : ℝ) (hm : b.Mem r s) (hrs : r ≤ s) : F r s := by
  induction t generalizing b with
  | leaf =>
    rcases Bool.or_eq_true_iff.mp hc with hskip | hgood
    · have hq : b.sh < b.rl := of_decide_eq_true hskip
      have hh : (b.sh:ℝ) < (b.rl:ℝ) := by exact_mod_cast hq
      exact ((lt_irrefl _ (hh.trans_le (hm.1.trans (hrs.trans hm.2.2.2))))).elim
    · exact hleaf b r s hgood hm hrs
  | splitR tl tr ihl ihr =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    rcases le_total r (b.rmid:ℝ) with h | h
    · exact ihl b.rleft hl ⟨hm.1,h,hm.2.2⟩
    · exact ihr b.rright hr ⟨h,hm.2⟩
  | splitS tl tr ihl ihr =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    rcases le_total s (b.smid:ℝ) with h | h
    · exact ihl b.sleft hl ⟨hm.1,hm.2.1,hm.2.2.1,h⟩
    · exact ihr b.sright hr ⟨hm.1,hm.2.1,h,hm.2.2.2⟩

def root : Box := ⟨0,3,0,3⟩

theorem compact_of_check {leafCheck : Box → Bool} {F : ℝ → ℝ → Prop}
    (hleaf : ∀ b r s, leafCheck b = true → b.Mem r s → r ≤ s → F r s)
    (t : Tree) (hc : check leafCheck root t = true)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ 3) : F r s := by
  exact sound hleaf t root hc r s (by
    unfold Box.Mem root
    norm_num
    exact ⟨hr,hrs.trans hs,hr.trans hrs,hs⟩) hrs

#print axioms compact_of_check
end AgrawalIV1.JointCover
