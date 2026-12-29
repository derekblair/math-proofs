import MathProofs.DyadicRank.StoredBuildBlockShift

/-! The two-row binder can start with arbitrary scratch. In particular
the right summand can reuse the left summand's workspace. -/
namespace DyadicRank.StoredBuild.Block
open Tape (Formula Code run)
open Tape.Formula (File slot slot_ne value)
open Tape.Ram (SimpleCode)
open StoredBind (Aux fill order body finish mass room fill_run ascending source listed
  body_run simple_cons body_spec fill_spec)
variable {I R : Type} {m : ℕ} [CommRing R]

def localCode (f : Aux m → Formula I) (g : Formula (I ⊕ Aux m)) :
    Code (File I (g.size + mass f)) :=
  let u := g.size + mass f
  fill u f (order m) (body u g (2*m+1) (finish I m u))

theorem local_spec (f : Aux m → Formula I) (g : Formula (I ⊕ Aux m))
    (ha : (atom f g).Simple) :
    SimpleCode (localCode f g) ∧ (localCode f g).length = (atom f g).cost := by
  let u := g.size + mass f
  have hs : SimpleCode (finish I m u) :=
    simple_cons _ _ (Or.inr (Or.inl rfl)) (SimpleCode.single _ _ True.intro)
  rw [Simple] at ha
  obtain ⟨hb,hl⟩ := body_spec g ha.2 (2*m+1) _ hs
  obtain ⟨hf,he⟩ := fill_spec f ha.1 (order m) _ hb
  rw [hl] at he
  change (localCode f g).length = mass f + (g.size + 2) at he
  exact ⟨hf,he.trans (by rw [cost]; omega)⟩

theorem local_run [DecidableEq I] (f : Aux m → Formula I) (g : Formula (I ⊕ Aux m))
    (x : File I (g.size + mass f) → R) :
    let u := g.size + mass f
    let z := run (localCode f g) x
    z (slot I u 0) = eval (fun i => x (.inl i)) (atom f g) ∧
      ∀ i, z (.inl i) = x (.inl i) := by
  let u := g.size + mass f
  let v := fun i => x (.inl i)
  let w := Sum.elim v (fun a => value v (f a))
  obtain ⟨hf,hg⟩ := room f g
  obtain ⟨y,ht,hi,_,ha⟩ := fill_run f hf (order m) (ascending m) x
  have hy : ∀ i, y (source m u i) = w i := by
    intro i
    cases i with
    | inl j => exact hi j
    | inr a => exact ha a (listed a)
  obtain ⟨z,hs,hz,_,he⟩ := body_run w g (2*m+1) le_rfl hg y hy
  have hu : 2*m+1 ≤ u := (Nat.le_add_right _ _).trans hg
  have hn := (slot_ne I (Nat.succ_pos _) hu).symm
  dsimp only [localCode]
  rw [ht,hs]
  constructor
  · change run (finish I m u) z (slot I u 0) = value w g
    simp only [finish,run,Tape.eval,Function.update_self,Function.update_of_ne hn,
      Int.cast_one,one_mul,he]
  · intro i
    have h : Sum.inl i ≠ slot I u 0 := by simp [slot]
    simp only [finish,run,Function.update_of_ne h]
    exact hz (.inl i)

end DyadicRank.StoredBuild.Block
