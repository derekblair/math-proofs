import MathProofs.HasseJump.AnnotationBins

/-! # Fixed-length blocks of questions

The query for a block receives the remaining prefix. It uses only as
many bits as the block has positions. The finite set of words paired
with their outputs is a specification of the table.
-/

namespace HasseJump.Clique.Verifier
open Finset
open scoped Classical
noncomputable section

def agrees : List Bool → List Bool → Prop
  | [], _ => True
  | _ :: _, [] => True
  | a :: p, b :: w => a = b ∧ agrees p w

theorem agrees_append (p u v : List Bool) :
    agrees p (u ++ v) ↔ agrees p u ∧ agrees (p.drop u.length) v := by
  induction u generalizing p with
  | nil => cases p <;> simp [agrees]
  | cons b u ih =>
    cases p with
    | nil => simp [agrees]
    | cons a p => simp [agrees,ih,and_assoc]

theorem agrees_prefix (p w : List Bool) :
    p.length ≤ w.length ∧ agrees p w ↔ p <+: w := by
  rw [List.prefix_iff_eq_take]
  induction p generalizing w with
  | nil => simp [agrees]
  | cons a p ih =>
    cases w with
    | nil => simp
    | cons b w =>
      have len : (a :: p).length ≤ (b :: w).length ↔ p.length ≤ w.length :=
        ⟨Nat.le_of_succ_le_succ,Nat.succ_le_succ⟩
      rw [len,agrees]
      change _ ↔ a :: p = (b :: w).take (Nat.succ p.length)
      rw [List.take_succ_cons,List.cons.injEq,← ih w]
      tauto

abbrev Sheet (A : Type) := Finset (List Bool × A)

structure Block (A : Type) where
  width : ℕ
  query : List Bool → Bins A

namespace Block
variable {A B : Type}

structure Correct (b : Block A) (s : Sheet A) : Prop where
  len : ∀ x ∈ s, x.1.length = b.width
  unique : Set.InjOn Prod.fst (s : Set (List Bool × A))
  stored : ∀ p y, y ∈ (b.query p).keys → ∃ w, (w,y) ∈ s
  eval : ∀ p f, (b.query p).eval f = ∑ x ∈ s, if agrees p x.1 then f x.2 else 0

/-- Only the local choices at a single node are materialized as words. -/
def literal (n : ℕ) (s : Sheet A) : Block A :=
  ⟨n,fun p => (Bins.unit (s.filter fun x => agrees p x.1)).push Prod.snd⟩

theorem literal_correct {n : ℕ} {s : Sheet A} (len : ∀ x ∈ s, x.1.length = n)
    (unique : Set.InjOn Prod.fst (s : Set (List Bool × A))) : (literal n s).Correct s := by
  refine ⟨len,unique,?_,?_⟩
  · intro p y hy
    simp only [literal,Bins.push,Bins.unit] at hy
    obtain ⟨⟨w,a⟩,ha,eq⟩ := mem_image.mp hy
    change a = y at eq
    subst y
    exact ⟨w,(mem_filter.mp ha).1⟩
  intro p f
  simp only [literal,Bins.eval_push,Bins.eval_unit,sum_filter]

def map (g : A → B) (b : Block A) : Block B :=
  ⟨b.width,fun p => (b.query p).push g⟩

def relabel (g : A → B) (s : Sheet A) : Sheet B :=
  s.image fun x => (x.1,g x.2)

variable {b : Block A} {c : Block B} {s : Sheet A} {t : Sheet B}

theorem Correct.map (h : b.Correct s) (g : A → B) :
    (b.map g).Correct (relabel g s) := by
  constructor
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact h.len x hx
  · intro y hy z hz eq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    have same := h.unique hu hv eq
    rw [same]
  · intro p y hy
    simp only [Block.map,Bins.push] at hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨w,hw⟩ := h.stored p a ha
    rw [relabel]
    exact ⟨w,mem_image.mpr ⟨(w,a),hw,rfl⟩⟩
  · intro p f
    have inj : Set.InjOn (fun x : List Bool × A => (x.1,g x.2)) ↑s :=
      fun _ hx _ hy eq => h.unique hx hy (congrArg (fun x : List Bool × B => x.1) eq)
    simp only [Block.map,Bins.eval_push,h.eval,relabel,sum_image inj]

def prod (b : Block A) (c : Block B) : Block (A × B) :=
  ⟨b.width + c.width,fun p => (b.query p).times (c.query (p.drop b.width))⟩

def pack (x : (List Bool × A) × (List Bool × B)) : List Bool × A × B :=
  (x.1.1 ++ x.2.1,x.1.2,x.2.2)

def concat (s : Sheet A) (t : Sheet B) : Sheet (A × B) := (s ×ˢ t).image pack

private theorem split_word (h : b.Correct s) (k : c.Correct t) {x y : (List Bool × A) × (List Bool × B)}
    (hx : x ∈ s ×ˢ t) (hy : y ∈ s ×ˢ t) (eq : (pack x).1 = (pack y).1) : x = y := by
  obtain ⟨xs,xt⟩ := mem_product.mp hx
  obtain ⟨ys,yt⟩ := mem_product.mp hy
  have e : x.1.1 ++ x.2.1 = y.1.1 ++ y.2.1 := eq
  obtain ⟨l,r⟩ := List.append_inj' e ((k.len x.2 xt).trans (k.len y.2 yt).symm)
  exact Prod.ext (h.unique xs ys l) (k.unique xt yt r)

theorem Correct.prod (h : b.Correct s) (k : c.Correct t) :
    (b.prod c).Correct (concat s t) := by
  constructor
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨xs,xt⟩ := mem_product.mp hx
    change (x.1.1 ++ x.2.1).length = b.width + c.width
    rw [List.length_append,h.len x.1 xs,k.len x.2 xt]
  · intro y hy z hz eq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact congrArg pack (split_word h k hu hv eq)
  · rintro p ⟨u,v⟩ huv
    simp only [Block.prod,Bins.times,mem_product] at huv
    obtain ⟨x,hx⟩ := h.stored p u huv.1
    obtain ⟨y,hy⟩ := k.stored (p.drop b.width) v huv.2
    rw [concat]
    exact ⟨x ++ y,mem_image.mpr ⟨((x,u),(y,v)),mem_product.mpr ⟨hx,hy⟩,rfl⟩⟩
  · intro p f
    have inj : Set.InjOn pack ↑(s ×ˢ t) :=
      fun _ hx _ hy eq => split_word h k hx hy (congrArg Prod.fst eq)
    simp only [Block.prod,Bins.eval_times,h.eval,concat,sum_image inj,sum_product]
    apply sum_congr rfl
    intro x hx
    by_cases a : agrees p x.1
    · rw [if_pos a,k.eval]
      simp only [pack,agrees_append,h.len x hx,a,true_and]
    · simp [a,pack,agrees_append]

end Block
end
end HasseJump.Clique.Verifier
