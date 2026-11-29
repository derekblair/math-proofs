/- Local-splice and exact accounting lemmas for the written mobile lease theorem. -/
import Init.Omega
namespace MobileThreshold
universe u v w

def paste {I : Type u} {A : Type v} [DecidableEq I]
    (ids : List I) (x y : I → A) : I → A :=
  fun i => if i ∈ ids then y i else x i

theorem splice_sequence
    {I : Type u} {A : Type v} {K : Type w} [DecidableEq I]
    (valid : (I → A) → Prop) (key : (I → A) → K)
    (x y : I → A) (captured : List I)
    (hpatch : ∀ ids : List I, (∀ i ∈ ids, i ∈ captured) → valid (paste ids x y))
    (hlocal : ∀ a b, valid a → valid b → ∀ i : I,
        (∀ j, j ≠ i → a j = b j) → key a = key b)
    (hrecover : ∀ a, valid a → (∀ i ∈ captured, a i = y i) → key a = key y) :
    key x = key y := by
  have chain : ∀ L : List I, (∀ i ∈ L, i ∈ captured) → key (paste L x y) = key x := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons i tail ih =>
      intro hL
      have ht (j) (hj : j ∈ tail) : j ∈ captured := hL j (by simp [hj])
      calc
        key (paste (i :: tail) x y) = key (paste tail x y) :=
          hlocal _ _ (hpatch _ hL) (hpatch _ ht) i (by
            intro j hj
            simp [paste, hj])
        _ = key x := ih ht
  exact (chain captured (fun _ h => h)).symm.trans
    (hrecover _ (hpatch captured (fun _ h => h)) (by intro i h; simp [paste,h]))

theorem union_root_budget (f b stable prev next : Nat)
    (hf : stable ≤ f) (hp : prev ≤ b) (hn : next ≤ b) :
    stable + prev + next ≤ f + 2*b := by omega

theorem q_floor (q : Nat) (h : 13 ≤ q - 2*12) : 37 ≤ q := by omega

theorem fixture :
    4 + 2*4 = 12 ∧ 37 - 12 = 25 ∧
    5*(64-1)=315 ∧ 315*32=10080 ∧
    16+3309+37*(16+32)=5101 := by decide

#print axioms splice_sequence
#print axioms union_root_budget
#print axioms q_floor
#print axioms fixture
end MobileThreshold
