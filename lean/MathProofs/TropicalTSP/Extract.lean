import MathProofs.TropicalTSP.Formula

/-! Three weight levels expose the entire output support. Working directly
at the middle level avoids inserting shifts or assuming a homogeneous tree. -/
noncomputable section
namespace TSP.Tree
open Finset
open scoped Classical
variable {V : Type} {P : Family V} {d : ℕ} {f : Tree V} {k : ℝ}

lemma tangent (k : ℝ) (f : Tree V) (w : Weight V) {m : Bag V} (hm : m ∈ f.live k) :
    f.eval w ≤ f.uniform k + value w m - (m.card : ℝ)*k := by
  induction f generalizing m with
  | var e h =>
    simp only [live,mem_singleton] at hm
    subst m
    simp [uniform,eval,value]
  | const r =>
    simp only [live,mem_singleton] at hm
    subst m
    simp [uniform,eval,value]
  | plus a b ha hb =>
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_join.mp hm
    have he : (a.plus b).uniform k = a.uniform k + b.uniform k := rfl
    rw [eval,he,value_add,Multiset.card_add,Nat.cast_add]
    linarith [ha hx,hb hy]
  | best a b ha hb =>
    have he : (a.best b).uniform k = min (a.uniform k) (b.uniform k) := rfl
    rw [eval,he]
    rw [live] at hm
    split at hm
    next h => rw [min_eq_left h.le]; exact (min_le_left ..).trans (ha hm)
    next h =>
      rw [min_eq_right (le_of_not_gt h)]
      split at hm
      · exact (min_le_right ..).trans (hb hm)
      next h' =>
        rcases mem_union.mp hm with h₁|h₂
        · rw [le_antisymm (le_of_not_gt h) (le_of_not_gt h')]
          exact (min_le_left ..).trans (ha h₁)
        · exact (min_le_right ..).trans (hb h₂)

lemma unchanged (k : ℝ) (w : Weight V) (hw : ∀ e, k ≤ w e) (f : Tree V)
    (he : f.eval w = f.uniform k) :
    ∃ m ∈ f.live k, ∀ e ∈ m, w e = k := by
  induction f with
  | var e h => exact ⟨{e}, by simp [live], by simpa [eval,uniform] using he⟩
  | const r => exact ⟨0,by simp [live],by simp⟩
  | plus a b ha hb =>
    change a.eval w + b.eval w = a.uniform k + b.uniform k at he
    have a' : a.uniform k ≤ a.eval w := a.monotone hw
    have b' : b.uniform k ≤ b.eval w := b.monotone hw
    obtain ⟨x,hx,hx'⟩ := ha (by linarith)
    obtain ⟨y,hy,hy'⟩ := hb (by linarith)
    refine ⟨x+y,mem_join.mpr ⟨x,hx,y,hy,rfl⟩,fun e h => ?_⟩
    exact (Multiset.mem_add.mp h).elim (hx' e) (hy' e)
  | best a b ha hb =>
    change min (a.eval w) (b.eval w) = min (a.uniform k) (b.uniform k) at he
    have a' : a.uniform k ≤ a.eval w := a.monotone hw
    have b' : b.uniform k ≤ b.eval w := b.monotone hw
    rw [live]
    rcases le_total (a.eval w) (b.eval w) with h|h
    · rw [min_eq_left h] at he
      obtain ⟨m,hm,hm'⟩ := ha (le_antisymm (he.trans_le (min_le_left ..)) a')
      refine ⟨m,?_,hm'⟩
      have h' := a'.trans (he.trans_le (min_le_right ..))
      split
      · exact hm
      · rw [ite_eq_right (not_lt_of_ge h')]
        exact mem_union_left _ hm
    · rw [min_eq_right h] at he
      obtain ⟨m,hm,hm'⟩ := hb (le_antisymm (he.trans_le (min_le_right ..)) b')
      have h' := b'.trans (he.trans_le (min_le_left ..))
      rw [ite_eq_right (not_lt_of_ge h')]
      refine ⟨m,?_,hm'⟩
      split
      · exact hm
      · exact mem_union_right _ hm

def UniformSize (P : Family V) (d : ℕ) := ∀ m ∈ P, m.card = d ∧ m.Nodup

lemma uniform_eq (hp : UniformSize P d) (h : Tests k f P) (z : ℝ)
    (hz : z = k ∨ z = k+1 ∨ z = k+2) : f.uniform z = (d : ℝ)*z := by
  obtain ⟨m,hm,e⟩ := (h (fun _ => z) (fun _ _ => hz)).1
  rw [value_const,(hp m hm).1] at e
  exact e.symm

lemma degree (hp : UniformSize P d) (h : Tests k f P) {m : Bag V}
    (hm : m ∈ f.live (k+1)) : m.card = d := by
  have lo := tangent (k+1) f (fun _ => k) hm
  have hi := tangent (k+1) f (fun _ => k+2) hm
  rw [value_const, ← uniform, uniform_eq hp h _ (.inl rfl),
    uniform_eq hp h _ (.inr (.inl rfl))] at lo
  rw [value_const, ← uniform, uniform_eq hp h _ (.inr (.inr rfl)),
    uniform_eq hp h _ (.inr (.inl rfl))] at hi
  exact_mod_cast (show (m.card : ℝ) = d by linarith)

def expose (z : ℝ) (m : Bag V) : Weight V := fun e => if e ∈ m then z else z+1

lemma expose_self (z : ℝ) (m : Bag V) : value (expose z m) m = m.card*z := by
  rw [← value_const]
  unfold value
  congr 1
  exact Multiset.map_congr rfl fun e he => by simp [expose,he]

lemma expose_min (z : ℝ) (m n : Bag V) :
    n.card*z ≤ value (expose z m) n ∧ (value (expose z m) n ≤ n.card*z → n ⊆ m) := by
  induction n using Multiset.induction_on with
  | empty => simp [value]
  | cons a n ih =>
    have he : value (expose z m) (a ::ₘ n) = expose z m a + value (expose z m) n := by
      simp [value]
    rw [Multiset.card_cons,Nat.cast_add,Nat.cast_one,he]
    by_cases h : a ∈ m
    · rw [show expose z m a = z by simp [expose,h]]
      exact ⟨by linarith [ih.1],fun hh => Multiset.cons_subset.mpr ⟨h,ih.2 (by linarith)⟩⟩
    · rw [show expose z m a = z+1 by simp [expose,h]]
      exact ⟨by linarith [ih.1],fun hh => by exfalso; linarith [ih.1]⟩

theorem extract (hp : UniformSize P d) (h : Tests k f P) : f.live (k+1) = P := by
  have sub : f.live (k+1) ⊆ P := by
    intro m hm
    have hd := degree hp h hm
    have ht : Triple k (expose k m) := by intro e _; unfold expose; split <;> simp
    obtain ⟨n,hn,en⟩ := (h _ ht).1
    have ht' := tangent (k+1) f (expose k m) hm
    rw [uniform_eq hp h _ (.inr (.inl rfl)),expose_self,hd] at ht'
    have hsub := (expose_min k m n).2 (by rw [en,(hp n hn).1]; linarith)
    have he := Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset (hp n hn).2).mpr hsub)
      (by rw [hd,(hp n hn).1])
    exact he ▸ hn
  apply Subset.antisymm sub
  intro m hm
  have ht : Triple k (expose (k+1) m) := by
    intro e _
    unfold expose
    split
    · exact .inr (.inl rfl)
    · exact .inr (.inr (by ring))
  have hw (e) : k+1 ≤ expose (k+1) m e := by unfold expose; split <;> linarith
  have he : f.eval (expose (k+1) m) = f.uniform (k+1) := by
    apply le_antisymm _ (f.monotone hw)
    rw [← uniform, uniform_eq hp h _ (.inr (.inl rfl))]
    exact ((h _ ht).2 m hm).trans (by rw [expose_self,(hp m hm).1])
  obtain ⟨n,hn,hn'⟩ := unchanged _ _ hw f he
  have hsub : n ⊆ m := by
    intro e hne
    by_contra he'
    have := hn' e hne
    simp [expose,he'] at this
  have hn'' := hp n (sub hn)
  have eq := Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hn''.2).mpr hsub)
    (by rw [hn''.1,(hp m hm).1])
  exact eq ▸ hn

end TSP.Tree
