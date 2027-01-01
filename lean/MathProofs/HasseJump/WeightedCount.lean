import MathProofs.HasseJump.WeightedCompleteness
import MathProofs.HasseJump.WeightedSoundness

/-! # Prefix counts of distinct signed winners

The optimum is always the unconditional optimum. A prefix that permits
only strictly worse selections has answer zero.
-/

namespace HasseJump.Clique.Verifier.Weighted.Ties
open Finset
open SignedDecisions (clip winners mem_winners Selection)
open scoped Classical
noncomputable section

variable {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype K]
  {xs : List V} {ks : List K} {w : V × V → ℤ} {t : Term V K}

def hits (xs : List V) (ks : List K) (w : V × V → ℤ) (t : Term V K) (p : List Bool) :=
  (sheet xs ks w t).filter fun x =>
    p <+: x.1 ∧ finalBit (value xs (clip w) t) x.2 = true

theorem count_words (xs : List V) (w : V × V → ℤ) (all : ∀ i, i ∈ ks)
    (t : Term V K) (p : List Bool) :
    count xs ks w t p = ((hits xs ks w t p).image Prod.fst).card := by
  obtain ⟨b,ok,m⟩ := accounts xs w all t
  have inj : Set.InjOn Prod.fst ↑(hits xs ks w t p) :=
    fun _ hx _ hy e => ok.unique (mem_filter.mp hx).1 (mem_filter.mp hy).1 e
  have ones : (hits xs ks w t p).card = ∑ _x ∈ hits xs ks w t p, (1 : ℕ) := by
    rw [sum_const,smul_eq_mul,mul_one]
  let test := fun c : Cell V K =>
    if p.length ≤ (book xs ks w t).width ∧ finalBit (value xs (clip w) t) c = true
      then 1 else (0 : ℕ)
  refine (m.eval p test).trans ?_
  rw [ok.eval,card_image_of_injOn inj,ones,hits,sum_filter]
  apply sum_congr rfl
  intro x hx
  simp only [test,← agrees_prefix,ok.len x hx,m.width]
  by_cases e : agrees p x.1 <;> simp [e]

variable [Fintype V] {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]
  {D : V → V → Prop}

theorem accepted_word (all : ∀ x, x ∈ xs) (term : t.Presents true D)
    (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y) {bits : List Bool} {c : Cell V K}
    (m : (bits,c) ∈ sheet xs ks w t) (pass : finalBit (value xs (clip w) t) c = true) :
    ∃ S ∈ winners w lt, answers ks t S = bits := by
  cases c with
  | none => simp [finalBit] at pass
  | some z =>
    obtain ⟨_,X,f,s,parse,h⟩ := trace_cell m
    rw [finalBit,Bool.and_eq_true,decide_eq_true_eq,Sparse.pass_iff,h.gain.report] at pass
    obtain ⟨S,inside⟩ := parse.selection term
    obtain ⟨legal,bd,ok⟩ := (parse.pass_named term reach inside).mp pass.1
    exact ⟨S,(h.winner all term reach ok legal inside bd).mpr ⟨pass.2,rfl⟩,
      (parse.read term.1 ok legal inside bd).symm⟩

theorem winning_word (all : ∀ x, x ∈ xs) (term : t.Presents true D)
    (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y) (ks : List K)
    {S : Selection V} (win : S ∈ winners w lt) :
    ∃ c, (answers ks t S,c) ∈ sheet xs ks w t ∧ finalBit (value xs (clip w) t) c = true := by
  have ok := ((mem_winners w lt S).mp win).1
  obtain ⟨X,f,s,parse,legal,inside,bd⟩ := write ks term.context (covers_arc reach)
    (fun x y e => (reach x y).mpr (.single e)) ok
  obtain ⟨z,d,h,put⟩ := survives xs w parse
  obtain ⟨score,zero⟩ := (h.winner all term reach ok legal inside bd).mp win
  have pass : Sparse.pass z.1.1 = true := by
    rw [Sparse.pass_iff,h.gain.report]
    exact (parse.pass_named term reach inside).mpr ⟨legal,bd,ok⟩
  exact ⟨some z,put (h.gain.at_value pass score) zero,
    Bool.and_eq_true_iff.mpr ⟨pass,decide_eq_true score⟩⟩

def family (ks : List K) (w : V × V → ℤ) (t : Term V K) (lt : V → V → Prop)
    [DecidableRel lt] (p : List Bool) :=
  (winners w lt).filter fun S => p <+: answers ks t S

theorem hit_image (all : ∀ x, x ∈ xs) (term : t.Presents true D)
    (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (ks : List K) (w : V × V → ℤ) (p : List Bool) :
    (hits xs ks w t p).image Prod.fst = (family ks w t lt p).image (answers ks t) := by
  ext bits
  constructor
  · intro hb
    obtain ⟨⟨u,c⟩,m,rfl⟩ := mem_image.mp hb
    obtain ⟨row,pre,pass⟩ := mem_filter.mp m
    obtain ⟨S,win,e⟩ := accepted_word all term reach row pass
    exact mem_image.mpr ⟨S,mem_filter.mpr ⟨win,by rw [e]; exact pre⟩,e⟩
  · intro hb
    obtain ⟨S,m,rfl⟩ := mem_image.mp hb
    obtain ⟨win,pre⟩ := mem_filter.mp m
    obtain ⟨c,row,pass⟩ := winning_word all term reach ks win
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨row,pre,pass⟩,rfl⟩

theorem count_eq (all : ∀ x, x ∈ xs) (palette : ∀ i, i ∈ ks)
    (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (w : V × V → ℤ) (p : List Bool) :
    count xs ks w t p = (family ks w t lt p).card := by
  rw [count_words xs w palette,hit_image all term reach]
  apply card_image_of_injOn
  intro S hs T ht e
  exact answers_inj term reach palette ((mem_winners w lt S).mp (mem_filter.mp hs).1).1
    ((mem_winners w lt T).mp (mem_filter.mp ht).1).1 e

end
end HasseJump.Clique.Verifier.Weighted.Ties
