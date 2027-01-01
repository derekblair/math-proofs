import MathProofs.HasseJump.ExpressionTwoPath
import MathProofs.HasseJump.ExpressionParts
import MathProofs.HasseJump.ExpressionNeighborhoods

/-! # At most four order profiles per component with two colours

In a triangle-free graph with no induced four-vertex path, walking
two edges leaves the open neighbourhood unchanged. Compare all walks
with the greatest name in their component. A single extra bit records
the orientation of the covers.
-/

namespace HasseJump.Clique.Search.Two
open HasseTreedepth Param Frontier.Exact
open Profiles (project quotient embed adjacent)

variable (p : Poset)

private theorem triangle (a b c : Fin p.code.N) (ab : HasseAdj p.code.rel a b)
    (bc : HasseAdj p.code.rel b c) : ¬ HasseAdj p.code.rel a c := by
  have chain (x y z) (l : Covers p.code.rel x y) (r : Covers p.code.rel y z)
      (e : HasseAdj p.code.rel x z) : False := by
    rcases e with xz | zx
    · exact xz.2 y l.1 r.1
    exact p.isPoset.irrefl x (p.isPoset.trans x z x (p.isPoset.trans x y z l.1 r.1) zx.1)
  intro ac
  rcases ab with u | u <;> rcases bc with v | v
  · exact chain _ _ _ u v ac
  · rcases ac with e | e
    · exact chain _ _ _ e v (.inl u)
    exact chain _ _ _ e u (.inl v)
  · rcases ac with e | e
    · exact chain _ _ _ u e (.inl v)
    exact chain _ _ _ v e (.inl u)
  exact chain _ _ _ v u (Or.symm ac)

theorem two_steps (small : coverWidth p ≤ 2) (a b c : Fin p.code.N)
    (ab : HasseAdj p.code.rel a b) (bc : HasseAdj p.code.rel b c) :
    adjacent p a = adjacent p c := by
  obtain ⟨t,h⟩ := ((cover_spec p).2.1 2).mpr small
  have read (x y) : t.edge false x y ↔ HasseAdj p.code.rel x y := h.2.2 x y
  have close (i j k l) (u : HasseAdj p.code.rel i j) (v : HasseAdj p.code.rel j k)
      (w : HasseAdj p.code.rel k l) : HasseAdj p.code.rel i l :=
    (read i l).mp (no_path h.1 i j k l ((read i j).mpr u) ((read j k).mpr v)
      ((read k l).mpr w) (mt (read i k).mp (triangle p i j k u v))
      (mt (read j l).mp (triangle p j k l v w)))
  ext z
  simp only [Profiles.adjacent,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨close c b a z (Or.symm bc) (Or.symm ab),close a b c z ab bc⟩

private theorem near (small : coverWidth p ≤ 2) (a z : Fin p.code.N)
    (eq : Blocks.label p a.val = z.val) :
    HasseAdj p.code.rel a z ∨ adjacent p a = adjacent p z := by
  have walk := (Blocks.reached_iff p a z).mp (eq ▸ Blocks.label_mem p a)
  clear eq
  induction walk with
  | single e => exact e.elim (fun h => .inr (congrArg (adjacent p) h)) Or.inl
  | @tail i j _ e ih =>
    rcases e with rfl | ij
    · exact ih
    rcases ih with ai | same
    · exact .inr (two_steps p small a i j ai ij)
    have mem (x : Fin p.code.N) : j ∈ adjacent p x ↔ HasseAdj p.code.rel x j := by
      simp only [Profiles.adjacent,Finset.mem_filter,Finset.mem_univ,true_and]
      rfl
    have m := (mem i).mpr ij
    rw [← same] at m
    exact .inl ((mem a).mp m)

theorem local_profiles (small : coverWidth p ≤ 2) (i : ℕ) (hi : i < p.code.N) :
    (quotient (Parts.part p i)).code.N ≤ 4 := by
  classical
  let z : Fin p.code.N := ⟨i,hi⟩
  let q := Parts.part p i
  let f := fun a : Fin (quotient q).code.N => Parts.name p i (embed q a)
  let bit := fun a => decide (HasseAdj p.code.rel (f a) z)
  let key := fun a => (bit a,sends (Covers p.code.rel) ∅ (f a))
  have same (a b) (e : bit a = bit b) : adjacent p (f a) = adjacent p (f b) := by
    by_cases ha : HasseAdj p.code.rel (f a) z
    · have hb : HasseAdj p.code.rel (f b) z :=
        of_decide_eq_true (e.symm.trans (decide_eq_true ha))
      exact two_steps p small _ _ _ ha (Or.symm hb)
    have hb : ¬ HasseAdj p.code.rel (f b) z := fun h =>
      ha (of_decide_eq_true (e.trans (decide_eq_true h)))
    exact ((near p small (f a) z (Parts.name_label p i _)).resolve_left ha).trans
      ((near p small (f b) z (Parts.name_label p i _)).resolve_left hb).symm
  have inj : Function.Injective key := by
    intro a b h
    have eq := Profiles.one_bit p (same a b (congrArg Prod.fst h)) (congrArg Prod.snd h)
    have localEq : project q (embed q a) = project q (embed q b) :=
      (Profiles.same_class q _ _).mpr fun v => (Profiles.same_class p _ _).mp eq (Parts.name p i v)
    rwa [Profiles.project_embed,Profiles.project_embed] at localEq
  simpa only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] using
    Fintype.card_le_of_injective key inj

end HasseJump.Clique.Search.Two
