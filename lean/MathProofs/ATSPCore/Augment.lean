import MathProofs.ATSPCore.Alternating

/-! Each increase of the alternating tree adds one occupied column.
Thus at most one plus the old number of columns is sufficient fuel. -/
noncomputable section
namespace ATSPCore.Hungarian
open Finset
open scoped Classical
variable {V : Type}

def owner (t : Tree V) (D : Finset V) (x y : V) :=
  ∃ r ∈ D.erase x, t.alt x r = y

def augment (w : Table V) (U D L : Finset V) : ℕ → Tree V → Option (Plan V)
  | 0, _ => none
  | k+1, t =>
    match pick w U t with
    | none => none
    | some (x,y) =>
      let u := raiseDual t (slack w t (x,y))
      if h : owner u D x y then augment w U D L k (grow u x y h.choose)
      else some (close u L x y)

def Result (w : Table V) (R U D : Finset V) : Option (Plan V) → Prop
  | none => ¬ Has w R U
  | some a => Good w R U D a

variable {R U D L : Finset V} {t : Tree V} {w : Table V} {k : ℕ}

theorem augment_spec (h : Inv w R U D L t) (sub : D ⊆ R) (inc : L ⊆ U)
    (fuel : L.card < t.Y.card + k) : Result w R U D (augment w U D L k t) := by
  induction k generalizing t with
  | zero =>
    have := card_le_card h.cols
    omega
  | succ k ih =>
    rw [augment]
    cases hp : pick w U t with
    | none => exact stuck h sub hp
    | some p =>
      obtain ⟨x,y⟩ := p
      let u := raiseDual t (slack w t (x,y))
      obtain ⟨inv,hx,hy,hn,he,eq⟩ := raise_inv h sub hp
      change Result w R U D (if a : owner u D x y then
        augment w U D L k (grow u x y a.choose) else some (close u L x y))
      split
      next a =>
        have step := grow_inv inv hx hn he eq a.choose_spec.1 a.choose_spec.2
        apply ih step
        change L.card < (insert y u.Y).card + k
        rw [card_insert_of_notMem hn]
        change L.card < t.Y.card + 1 + k
        omega
      next a =>
        have free : y ∉ L := fun e => a ((inv.tight x hx).bij.onto _ e)
        exact show Good w R U D (close u L x y) from
          ⟨insert_subset hy inc,inv.dual,patch_tight (inv.rows hx) free (inv.tight x hx) he eq⟩

def base (w : Table V) (U : Finset V) : Plan V :=
  ⟨∅,⟨fun x => -(∑ y ∈ U, |cost w x y|),fun _ => 0⟩,id⟩

lemma base_spec (w : Table V) (R U : Finset V) : Good w R U ∅ (base w U) := by
  refine ⟨empty_subset _,?_,⟨⟨by simp,by simp,by simp [base]⟩,by simp,by simp⟩⟩
  intro x _ y hy _
  have le : |cost w x y| ≤ ∑ z ∈ U, |cost w x z| :=
    single_le_sum (f := fun z => |cost w x z|) (fun _ _ => abs_nonneg _) hy
  simp only [base,add_zero]
  exact (neg_le_neg le).trans (neg_abs_le _)

def build (w : Table V) (U : Finset V) : List V → Option (Plan V)
  | [] => some (base w U)
  | x::l => (build w U l).bind fun a =>
      augment w U (insert x l.toFinset) a.L (a.L.card+1) (seed a x)

theorem build_spec {l : List V} (nd : l.Nodup) (sub : l.toFinset ⊆ R) :
    Result w R U l.toFinset (build w U l) := by
  induction l with
  | nil => exact base_spec w R U
  | cons x l ih =>
    rw [List.toFinset_cons] at sub ⊢
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp nd
    have good := ih hl (insert_subset_iff.mp sub).2
    rw [build]
    cases e : build w U l with
    | none =>
      rw [e] at good
      exact good
    | some a =>
      rw [e] at good
      have h : Good w R U l.toFinset a := good
      exact augment_spec (seed_inv h (x := x) (by simpa using hx)) sub h.sub (by simp [seed])

def solve (R U : Finset V) (w : Table V) : Option ℤ :=
  (build w U R.toList).map fun a => ∑ x ∈ R, cost w x (a.f x)

theorem correct (sq : R.card = U.card) (w : Table V) (c : ℤ) :
    Word.Le (solve R U w) c ↔ Perfect R U w c := by
  have res := build_spec (w := w) (U := U) (R := R) (nodup_toList R) (by simp)
  rw [toList_toFinset] at res
  unfold solve
  cases e : build w U R.toList with
  | none =>
    rw [e] at res
    have no : ¬ Has w R U := res
    refine iff_of_false (by simp [Word.Le]) ?_
    rintro ⟨f,d,b,h,_⟩
    exact no ⟨f,b,fun x hx => by simp [h x hx]⟩
  | some a =>
    rw [e] at res
    have h : Good w R U R a := res
    rw [optimum h sq]
    simp [Word.Le]

end ATSPCore.Hungarian
