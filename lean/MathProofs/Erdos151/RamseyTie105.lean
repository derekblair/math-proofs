import MathProofs.Erdos151.RamseyMap100

/-! Choose a second minimum among roots in the original score window.
The comparison uses the degrees and neighbor degree sums at the restored
slots. Ties in both comparisons are allowed. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.Tie105
open Slots99 Slot PackedCuts.Local PackedCuts.Local.Last Window94

def pref (n d : ℕ) := (if d = (n+1)/5 then 0 else d+1) * 4194304

def cost (n : ℕ) (g xs : Graph) (i : Slot) :=
  pref n (degree g xs i) +
    ∑ j ∈ neighborhood g xs i, (64 * degree g xs j + total g xs j)^2

abbrev Window := List (ℕ × ℕ)

def keep (cuts : Window) (n a e d c : ℕ) (g xs : Graph) : Bool :=
  Map100.keep a e d c g xs && decide (∀ i ∈ slots g xs,
    let x := degree g xs i
    let s := total g xs i
    (x, e-s) ∈ cuts →
    2*c + 2*(d*d) + a*x + 2*s = 2*e + 2*(x*x) + a*d →
    cost n g xs root ≤ cost n g xs i)

def Stages (V : Type) (k n e a : ℕ) (cuts : Window) (P : Graph → Prop) : Prop :=
  ∀ z ∈ cuts, ∃ base : Family, Known V k (n-(z.1+1)) z.2 base ∧
    ∀ g ∈ base, ∀ xs ∈ completions g k z.1 (e-(z.2+z.1)),
      keep cuts n a e z.1 z.2 g xs = true → Image P g n xs

noncomputable section
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {v : V}
    {k n e a : ℕ} {P : Graph → Prop} {cuts : Window}

def price (n : ℕ) (G : SimpleGraph V) (S : Finset V) (v : V) :=
  pref n (neighborsIn G S v).card +
    ∑ y ∈ neighborsIn G S v, (64 * (neighborsIn G S y).card + rowsum G S y)^2

theorem transport {g : Graph} {f : ℕ → V} {ws : List V} {p : V → ℕ}
    (h : Thin G S k) (m : v ∈ S) (r : Layout G (dual G S v) g f)
    (nd : ws.Nodup) (allW : ws.toFinset = neighborsIn G S v)
    (enc : Encoded G S v g f p) {i : Slot} (u : i ∈ slots g (ws.map p)) :
    cost n g (ws.map p) i = price n G S (value v f ws i) := by
  let F := value v f ws
  let T := neighborhood g (ws.map p) i
  have sub : T ⊆ slots g (ws.map p) := filter_subset _ _
  have inj : Set.InjOn F ↑T := fun _ j _ l eq =>
    injective r nd allW (p := p) (legal.mp (sub j)) (legal.mp (sub l)) eq
  have image : T.image F = neighborsIn G S (F i) := by
    apply eq_of_subset_of_card_le
    · apply image_subset_iff.mpr
      intro j l
      exact mem_neighbors.mpr ⟨point m r allW (p := p) (legal.mp (sub l)),
        (link_correct h m r allW enc (legal.mp u) (legal.mp (sub l))).mp (mem_filter.mp l).2⟩
    rw [card_image_of_injOn inj]
    exact (Slots99.read h m r nd allW enc u).1.ge
  unfold cost price
  rw [(Slots99.read h m r nd allW enc u).1]
  congr 1
  rw [← image,sum_image inj]
  apply sum_congr rfl
  intro j l
  obtain ⟨d,t⟩ := Slots99.read h m r nd allW enc (sub l)
  rw [d,t]

set_option maxHeartbeats 1500000 in
theorem assemble (tests : Stages V k n e a cuts P)
    (h : Thin G S (k+1)) (size : S.card = n) (m : mass G S = 2*e)
    (best : Minimum G S a cuts) : ∃ g, P g ∧ ∃ f, Layout G S g f := by
  let D := fun x => (neighborsIn G S x).card
  let T := S.filter fun x => ∃ c, (D x,c) ∈ cuts ∧ mass G (dual G S x) = 2*c ∧
    ∀ w ∈ S, score G S x + a*D w ≤ score G S w + a*D x
  obtain ⟨v,j,cheapest⟩ := exists_min_image T (price n G S) (by
    obtain ⟨x,i,t⟩ := best
    exact ⟨x,mem_filter.mpr ⟨i,t⟩⟩)
  obtain ⟨i,c,mem,cut,least⟩ := mem_filter.mp j
  obtain ⟨base,known,check⟩ := tests _ mem
  have := dual_size (G := G) i
  unfold D at known
  obtain ⟨g,u,f,r⟩ := known (h.away i) (by omega) cut
  have := h.cross i
  have := h.mass_split i
  obtain ⟨ws,p,nd,allW,enc,found⟩ :=
    complete h i r rfl (t := e-(c+(neighborsIn G S v).card)) (by omega)
  have pass : keep cuts n a e (D v) c g (ws.map p) = true := by
    unfold keep Map100.keep
    rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    constructor
    · intro b l
      obtain ⟨hd,hs⟩ := Slots99.read h i r nd allW enc l
      rw [hd,hs]
      have q := point i r allW (p := p) (legal.mp l)
      have t := least _ q
      have := h.mass_split q
      unfold score at t
      unfold D at *
      omega
    intro b l
    dsimp only
    obtain ⟨hd,hs⟩ := Slots99.read h i r nd allW enc l
    rw [hd,hs,transport h i r nd allW enc l,
      transport h i r nd allW enc (legal.mpr (by rfl : valid g (ws.map p) root = true))]
    intro entry tie
    have q := point i r allW (p := p) (legal.mp l)
    have := h.mass_split q
    apply cheapest
    refine mem_filter.mpr ⟨q,_,entry,by omega,?_⟩
    intro y hy
    have t := least y hy
    unfold score at *
    unfold D at *
    omega
  obtain ⟨target,ok,len,order,cert⟩ := check g u _ found pass
  exact ⟨target,ok,realize h i r (size.trans len.symm) nd allW enc cert⟩

theorem middle_known [Fintype V] {gs : Family}
    (tests : Stages V 5 19 40 5 Window94.middle (· ∈ gs)) :
    Known V 6 19 40 gs := by
  intro A T h n m
  exact assemble tests h n m (at40 h n m)

open Positive97 Positive97.Guard100 in
theorem copy (tests : Stages (Fin 34) 6 25 67 6 Window94.outer Settled)
    {lo hi : ℕ} {X : Fin 34 → Finset (Fin 34)} (r : ResidualGraph lo hi X) (v : Fin 34)
    (cut : (neighborsIn r.graph univ v).card = 8 ∧
      mass r.graph (dual r.graph univ v) = 134) : Contains34 X := by
  have size := dual_size (G := r.graph) (mem_univ v)
  rw [card_univ,Fintype.card_fin,cut.1] at size
  have n : (dual r.graph univ v).card = 25 := by omega
  have h := r.thin34.away (mem_univ v)
  obtain ⟨g,p,f,layout⟩ := assemble tests h n cut.2 (Window94.at67 h n cut.2)
  rcases p with early|no|yes
  · exact (not_lt_of_ge cut.1.ge (layout.spoke_bound r.thin34 (mem_univ v) early)).elim
  · apply of_layout r layout cut.1
    intro xs j
    obtain ⟨m,pass⟩ := List.mem_filter.mp j
    exact (no xs m pass).elim
  exact of_layout r layout cut.1 yes.support

end
end Erdos151.ActiveCuts.RowMasks.CutSearch.Tie105
