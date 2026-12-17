import MathProofs.TomarPencil.ChartNames

/-! The three rows in a diagonal class have fifth symbols of
multiplicities two, zero and one in the first square. This exhausts
a common-symbol fiber and distinguishes all three classes. -/
namespace TomarPencil.TD.Skeleton.Selection
open Finset TomarPencil.Mixed
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {U : Finset P} {D : Finset (Finset P)} {o : P}
  {Q M : S.Selection U D o} {t : L} {F : Finset (Finset L)}


structure Band (Q : S.Selection U D o) (H : T.Subarray S.extra Q.I) where
  line : Bool → Ix → L
  single : Ix → L
  inside : ∀ b i, line b i ∈ H.rows
  other : ∀ i, single i ∈ H.rows
  near : ∀ b i, U ∈ T.agreements (single i) (line b i)
  apart : ∀ i, line false i ≠ line true i
  separate : ∀ b i j, single i ≠ line b j
  inj : Function.Injective single

namespace Band
variable {H : T.Subarray S.extra Q.I} (B : Q.Band H)

theorem distinct {i j : Ix} (h : U ∈ T.agreements (B.single i) (B.single j)) : i = j := by
  obtain ⟨u,x,a,b,c⟩ := agrees h
  have sub := H.restrict _ (B.other i) _ u (mem_erase.mp Q.quad.u).1 (mem_inter.mpr ⟨b,a⟩)
  have size := marked_freq H Q.quad.u (mem_inter.mpr ⟨a,sub⟩)
  have mem (d : Bool) : B.line d i ∈ T.fiber H.rows x := by
    obtain ⟨_,y,k,g,f⟩ := agrees (B.near d i)
    exact mem_filter.mpr ⟨B.inside d i,(same_symbol (H.sub (B.other i)) u k a g b) ▸ f⟩
  have eq : ({B.single i,B.line false i,B.line true i} : Finset L) = T.fiber H.rows x :=
    eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨B.other i,b⟩)
      (insert_subset (mem false) (singleton_subset_iff.mpr (mem true)))) (by
        unfold freq at size
        simp [size,B.apart,B.separate])
  have k : B.single j ∈ T.fiber H.rows x := mem_filter.mpr ⟨B.other j,c⟩
  rw [← eq] at k
  simp only [mem_insert,mem_singleton,B.separate,or_false] at k
  exact B.inj k.symm

theorem across (b c : Bool) (i j : Ix) (n : i ≠ j) :
    ∃! V, V ∈ Q.sides ∧ V ∈ T.agreements (B.line b i) (B.line c j) := by
  have r := H.sub (B.inside b i)
  have s := H.sub (B.inside c j)
  have diff : U ∉ T.agreements (B.line b i) (B.line c j) := fun h =>
    n (B.distinct (agree_trans s (agree_trans r (B.near b i) h) (agree_symm (B.near c j))))
  have ne : B.line b i ≠ B.line c j := by
    intro e
    obtain ⟨x,a,g⟩ := symbol_in r Q.parts.common
    exact diff (agree_col Q.parts.common a g (e ▸ g))
  obtain ⟨V,⟨v,w⟩,z⟩ := internal_agreement H (B.inside b i) (B.inside c j) ne
  rw [Q.quad.covers] at v
  refine ⟨V,⟨(mem_insert.mp v).resolve_left (fun h => diff (h ▸ w)),w⟩,?_⟩
  exact fun W k => z W ⟨(Q.side_col k.1).1,k.2⟩

theorem within (i : Ix) : Q.Far (B.line false i) (B.line true i) := by
  have pair := agree_trans (H.sub (B.other i)) (agree_symm (B.near false i)) (B.near true i)
  intro V v h
  exact (Q.side_col v).2 (card_le_one.mp
    (agreements_le (H.sub (B.inside false i)) (H.sub (B.inside true i)) (B.apart i)) _ h _ pair)

end Band

namespace Pairing
variable (B : Q.Pairing)

theorem bands (p : Input Q F) (d : Ix) (H : T.Subarray S.extra (Q.front d).I) :
    ∃ G : (Q.front d).Band H, ∀ i,
      B.a.E i ∈ T.symbols (G.line false i) ∧ B.b.E i ∈ T.symbols (G.line true i) := by
  have mem (i) : B.C i ∈ S.extra := by
    rw [B.a.inv_c d i]
    exact (B.left.cell d _).simple
  choose l a b using fun i => (H.fifth _ (B.a.e_mem i)).exists
  choose r u v using fun i => (H.fifth _ (B.b.e_mem i)).exists
  choose s g h using fun i => (H.fifth _ (mem i)).exists
  let f := T.freq (Q.front d).rows
  have two (i) : f (B.a.E i) = 2 := B.a.e_two i d
  have one (i) : f (B.C i) = 1 := by
    rw [B.a.inv_c d i]
    exact (B.left.cell d _).sc
  have zero (i) : f (B.b.E i) = 0 := by
    have e := (Q.front d).extra_freq (B.b.e_mem i)
    rw [Q.rev_front,B.b.e_two] at e
    unfold f
    omega
  have ne {x y m n} (t : m ∈ H.rows) (i : x ∈ S.extra) (j : y ∈ S.extra)
      (k : x ∈ T.symbols m) (w : y ∈ T.symbols n) (z : f x ≠ f y) : m ≠ n :=
    fun eq => z (congrArg f (same_symbol (H.sub t) S.column i j k (eq.symm ▸ w)))
  let line (c : Bool) := if c then r else l
  refine ⟨⟨line,s,?_,g,?_,?_,?_,?_⟩,fun i => ⟨b i,v i⟩⟩
  · intro c i
    cases c
    · exact a i
    exact u i
  · intro c i
    have rev : (Q.front d).rev.Cohort (B.b.E i) (B.C i) := by
      rw [Q.rev_front]; exact B.b.cohort d i
    have z := diagonal_class H p.pack (p.at_diag d) p.layouts (B.a.cohort d i) rev
      (a i) (b i) (u i) (v i) (g i) (h i)
    cases c
    · exact agree_symm z.2.1
    exact agree_symm z.2.2
  · intro i
    exact ne (a i) (B.a.e_mem i) (B.b.e_mem i) (b i) (v i) (by rw [two,zero]; decide)
  · intro c i j
    cases c
    · exact ne (g i) (mem i) (B.a.e_mem j) (h i) (b j) (by rw [one,two]; decide)
    exact ne (g i) (mem i) (B.b.e_mem j) (h i) (v j) (by rw [one,zero]; decide)
  intro i j e
  exact B.alphabet.1 (same_symbol (H.sub (g i)) S.column (mem i) (mem j) (h i) (e.symm ▸ h j))

end Pairing
end TomarPencil.TD.Skeleton.Selection
