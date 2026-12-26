import MathProofs.HasseJump.RankCache
import MathProofs.HasseJump.Terminal

/-! # Evaluating signed tables on the binary separator schedules -/
namespace HasseJump.Sheets
open Finset Frontier Frontier.Schedule
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] (p : Rule V) (w : Weight V) (H : Finset ℤ)

def overlap (b c : List V) := b.filter fun x => decide (x ∈ c)

/-- Only bag-sized sheets are integrated directly. An internal node
starts with no edges and absorbs the two routed subgraphs in order. -/
def evaluate : Frontier.Schedule V → Arcs V → Data
  | .tip b, E => store b.length H (model p w b.toFinset b E)
  | .fork b ls l r, E =>
    let left := read (evaluate l fun x y => E x y && route ls x y)
    let right := read (evaluate r fun x y => E x y && !route ls x y)
    let first := attach b l.root (overlap b l.root) (model p w b.toFinset b noArcs) left
    store b.length H (attach b r.root (overlap b r.root) first right)

theorem rows_bound (s : Frontier.Schedule V) (E : Arcs V) :
    (evaluate p w H s E).length ≤ s.root.length^s.root.length * 4^s.root.length * H.card := by
  cases s <;> rw [evaluate] <;> exact store_length _ _ _

variable {G : V → V → Prop} {D X L R : Finset V} {b ls : List V}
  {l r : Frontier.Schedule V}

structure Sound (G : V → V → Prop) (s : Frontier.Schedule V) (D : Finset V) : Prop where
  nd : s.root.Nodup
  inside : s.root.toFinset ⊆ D
  correct : ∀ E, Supported G D E →
    read (evaluate p w H s E) = model p w D s.root E

theorem sound_leaf (span : Spans w H) (nd : b.Nodup) (eq : b.toFinset = D) :
    Sound p w H G (.tip b) D := by
  subst D
  exact ⟨nd,Subset.refl _,fun E _ => read_model w H p span nd _ E⟩

theorem make_seam {A B : Finset V} {c : List V} {E F : Arcs V}
    (le : endsOf E ⊆ A) (ri : endsOf F ⊆ B) (lb : b.toFinset ⊆ A) (rb : c.toFinset ⊆ B)
    (nb : b.Nodup) (nc : c.Nodup) (meet : A ∩ B ⊆ b.toFinset)
    (common : ∀ x ∈ B ∩ b.toFinset, x ∈ c) (dis : ∀ x y, E x y → F x y = false) :
    Seam A B b c (overlap b c) E F := by
  refine ⟨le,ri,lb,rb,nb,nc,nb.filter _,?_,fun _ h => (List.mem_filter.mp h).1,?_,dis,?_⟩
  · ext x
    simp only [List.mem_toFinset,overlap,List.mem_filter,decide_eq_true_eq]
    constructor
    · exact fun h => mem_inter.mpr ⟨lb (List.mem_toFinset.mpr h.1),
        rb (List.mem_toFinset.mpr h.2)⟩
    · intro h
      exact ⟨List.mem_toFinset.mp (meet h),common _ (mem_inter.mpr ⟨(mem_inter.mp h).2,meet h⟩)⟩
  · exact fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  · exact fun _ a d => List.mem_toFinset.mp (meet (mem_inter.mpr ⟨le a,ri d⟩))

theorem sound_fork (span : Spans w H)
    (nb : b.Nodup) (bx : b.toFinset = X) (ml : ∀ x, x ∈ ls ↔ x ∈ L)
    (xd : X ⊆ D) (cover : L ∪ R = D) (meet : L ∩ R ⊆ X)
    (edge : ∀ x ∈ D, ∀ y ∈ D, G x y → (x ∈ L ∧ y ∈ L) ∨ (x ∈ R ∧ y ∈ R))
    (sl : Sound p w H G l L) (bl : ∀ x ∈ L ∩ X, x ∈ l.root)
    (sr : Sound p w H G r R) (br : ∀ x ∈ R ∩ X, x ∈ r.root) :
    Sound p w H G (.fork b ls l r) D := by
  subst X
  refine ⟨nb,xd,fun E h => ?_⟩
  let U := fun x y => E x y && route ls x y
  let W := fun x y => E x y && !route ls x y
  have u : Supported G L U := by
    intro x y e
    simp [U,route,ml] at e
    exact ⟨e.2.1,e.2.2,(h x y e.1).2.2⟩
  have v : Supported G R W := by
    intro x y e
    simp [W,route,ml] at e
    obtain ⟨dx,dy,g⟩ := h x y e.1
    rcases edge x dx y dy g with a|a
    · exact False.elim (e.2.elim (· a.1) (· a.2))
    exact ⟨a.1,a.2,g⟩
  have empty : endsOf (noArcs : Arcs V) ⊆ b.toFinset := by
    intro x hx
    simp [mem_endsOf,noArcs] at hx
  have m := make_seam empty u.ends (Subset.refl _) sl.inside nb sl.nd
    inter_subset_left bl (fun _ _ e => Bool.noConfusion e)
  have cap : (b.toFinset ∪ L) ∩ R ⊆ b.toFinset := by
    intro x hx
    obtain ⟨a,d⟩ := mem_inter.mp hx
    exact (mem_union.mp a).elim id fun t => meet (mem_inter.mpr ⟨t,d⟩)
  have n := make_seam (show endsOf U ⊆ b.toFinset ∪ L from u.ends.trans subset_union_right) v.ends
    subset_union_left sr.inside nb sr.nd cap br
    (fun x y e => by simp [W,(Bool.and_eq_true _ _).mp e |>.2])
  have total : b.toFinset ∪ L ∪ R = D := by rw [union_assoc,cover,union_eq_right.mpr xd]
  have skip : unionR noArcs U = U := by funext x y; simp [unionR,noArcs]
  have both : unionR U W = E := by
    funext x y
    unfold unionR U W
    cases route ls x y <;> simp
  change read (store b.length H (attach b r.root (overlap b r.root)
    (attach b l.root (overlap b l.root) (model p w b.toFinset b noArcs)
      (read (evaluate p w H l U))) (read (evaluate p w H r W)))) = model p w D b E
  rw [sl.correct U u,sr.correct W v,← attach_model p w m rfl,skip,
    ← attach_model p w n total,both,read_model w H p span nb]

end
end HasseJump.Sheets
