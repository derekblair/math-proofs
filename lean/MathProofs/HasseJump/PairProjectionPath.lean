import MathProofs.HasseJump.StarRadius

/-! # A five-edge obstruction in a surviving forest

Integrate a signed unit increment by deleting leaves. Any increasing
walk for the chosen key then realizes its full length as a difference
of potentials, including when shorter candidate walks leave the path.
-/

namespace HasseJump.PairProjection
open HasseTreedepth Finset Relation

variable {X : Type} {G : X → X → Prop} {A : Finset X}

def delta (key : X → ℕ) (x y : X) : ℤ :=
  if key x < key y then 1 else if key y < key x then -1 else 0

theorem potential (sym : ∀ x y, G x y → G y x) (forest : ForestAfter G A)
    (key : X → ℕ) (S : Finset X) (live : ∀ x ∈ S, x ∉ A) :
    ∃ f : X → ℤ, ∀ x ∈ S, ∀ y ∈ S, G x y → f y - f x = delta key x y := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨a,ma,leaf⟩ := forest S ne live
      obtain ⟨f,ok⟩ := ih (S.erase a) ⟨erase_subset _ _,fun m => (mem_erase.mp (m ma)).1 rfl⟩
        (fun x m => live x (mem_of_mem_erase m))
      have val : ∃ t : ℤ, ∀ y ∈ S, y ≠ a → G a y → f y - t = delta key a y := by
        by_cases has : ∃ b ∈ S, b ≠ a ∧ G a b
        · obtain ⟨b,mb,_,ab⟩ := has
          refine ⟨f b - delta key a b,fun y my _ ay => ?_⟩
          rw [leaf y my b mb ay ab]
          omega
        exact ⟨0,fun y my diff ay => (has ⟨y,my,diff,ay⟩).elim⟩
      obtain ⟨t,atLeaf⟩ := val
      refine ⟨fun x => if x = a then t else f x,?_⟩
      intro x mx y my xy
      by_cases u : x = a
      · subst x
        by_cases v : y = a
        · subst y
          simp [delta]
        simpa only [if_pos rfl,if_neg v] using atLeaf y my v xy
      by_cases v : y = a
      · subst y
        rw [if_pos rfl,if_neg u]
        have eq := atLeaf x mx u (sym _ _ xy)
        unfold delta at eq ⊢
        split_ifs at eq ⊢ <;> omega
      rw [if_neg v,if_neg u]
      exact ok x (mem_erase.mpr ⟨u,mx⟩) y (mem_erase.mpr ⟨v,my⟩) xy
    exact ⟨fun _ => 0,fun x mx => (ne ⟨x,mx⟩).elim⟩

theorem no_five [Fintype X] (sym : ∀ x y, G x y → G y x)
    (forest : ForestAfter G A) (four : FourAfter G A)
    {a b c d e f : X} (ab : surviving G A a b) (bc : surviving G A b c)
    (cd : surviving G A c d) (de : surviving G A d e) (ef : surviving G A e f)
    (key : X → ℕ) (h₁ : key a < key b) (h₂ : key b < key c)
    (h₃ : key c < key d) (h₄ : key d < key e) (h₅ : key e < key f) : False := by
  classical
  let S := univ.filter fun x => x ∉ A
  have mem (x : X) (hx : x ∉ A) : x ∈ S := mem_filter.mpr ⟨mem_univ _,hx⟩
  obtain ⟨g,ok⟩ := potential sym forest key S (fun x m => (mem_filter.mp m).2)
  have inc {x y} (edge : surviving G A x y) (lt : key x < key y) : g y - g x = 1 := by
    rw [ok x (mem x edge.1) y (mem y edge.2.1) edge.2.2,delta,if_pos lt]
  have gap : g f - g a = 5 := by
    have i := inc ab h₁
    have j := inc bc h₂
    have k := inc cd h₃
    have l := inc de h₄
    have m := inc ef h₅
    omega
  have step (x y) (hx : x ∉ A) (hy : y ∉ A) (edge : x = y ∨ G x y) :
      g y - g x ≤ 1 := by
    rcases edge with rfl | adj
    · omega
    rw [ok x (mem x hx) y (mem y hy) adj,delta]
    split_ifs <;> omega
  have path : ReflTransGen (surviving G A) a f :=
    .tail (.tail (.tail (.tail (.single ab) bc) cd) de) ef
  obtain ⟨x,y,z,hx,hy,hz,ax,xy,yz,zf⟩ := four a f ab.1 ef.2.1 path
  have i := step _ _ ab.1 hx ax
  have j := step _ _ hx hy xy
  have k := step _ _ hy hz yz
  have l := step _ _ hz ef.2.1 zf
  omega

end HasseJump.PairProjection
