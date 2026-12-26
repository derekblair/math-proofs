import MathProofs.Erdos151.RamseyCutComplete

/-! Certificates for the nonempty stages of the search. A proposed
numbering refers to the root, positions in the old numbering or
positions in the list of rows. Check all ordered pairs of positions. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.CutSearch

inductive Slot where
  | root
  | inner (i : ℕ)
  | spoke (i : ℕ)
  deriving DecidableEq

open Slot

def valid (g xs : List ℕ) : Slot → Bool
  | root => true
  | inner i => decide (i < g.length)
  | spoke j => decide (j < xs.length)

def link (g xs : List ℕ) : Slot → Slot → Bool
  | inner i, inner j => (g.getD i 0).testBit j
  | inner i, spoke j | spoke j, inner i => (xs.getD j 0).testBit i
  | root, spoke _ | spoke _, root => true
  | _, _ => false

def matchesOrder (g xs target : List ℕ) (order : List Slot) : Bool :=
  (List.range target.length).all fun i =>
    let a := order.getD i root
    valid g xs a && (List.range target.length).all fun j =>
      let b := order.getD j root
      decide (a = b → i = j) && decide ((target.getD i 0).testBit j = link g xs a b)

def certifies (g : List ℕ) (k d t : ℕ) (target : List ℕ)
    (cert : List (List ℕ × List Slot)) : Bool :=
  (completions g k d t).all fun xs =>
    cert.any fun c => decide (xs = c.1) && matchesOrder g xs target c.2

noncomputable section
open scoped Classical
variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {v : V}
    {g target : List ℕ} {f : ℕ → V} {ws : List V} {k d t : ℕ}

def value (v : V) (f : ℕ → V) (ws : List V) : Slot → V
  | root => v
  | inner i => f i
  | spoke j => ws.getD j v

theorem spoke_mem (allW : ws.toFinset = neighborsIn G S v) {i : ℕ} (a : i < ws.length) :
    ws.getD i v ∈ neighborsIn G S v := by
  rw [← allW,List.mem_toFinset,← List.getElem_eq_getD (h := a)]
  exact List.getElem_mem a

theorem point (m : v ∈ S) (r : Layout G (dual G S v) g f)
    (allW : ws.toFinset = neighborsIn G S v) {p : V → ℕ} {a : Slot}
    (ok : valid g (ws.map p) a = true) : value v f ws a ∈ S := by
  cases a with
  | root => exact m
  | inner i => exact (mem_dual.mp (r.point i (by simpa [valid] using ok))).1
  | spoke j => exact (mem_neighbors.mp (spoke_mem allW (i := j) (by simpa [valid] using ok))).1

theorem injective (r : Layout G (dual G S v) g f) (nd : ws.Nodup)
    (allW : ws.toFinset = neighborsIn G S v) {p : V → ℕ} {a b : Slot}
    (i : valid g (ws.map p) a = true) (j : valid g (ws.map p) b = true)
    (eq : value v f ws a = value v f ws b) : a = b := by
  have inQ (x) (u : x < g.length) := (mem_dual.mp (r.point x u)).2
  have near (x) (u : x < ws.length) := (mem_neighbors.mp (spoke_mem allW u)).2
  cases a <;> cases b <;> simp only [valid,List.length_map,decide_eq_true_eq,value] at i j eq
  · rfl
  · exact ((inQ _ j).1 eq.symm).elim
  · exact ((near _ j).ne eq).elim
  · exact ((inQ _ i).1 eq).elim
  · exact congrArg inner (r.inj _ i _ j eq)
  · exact ((inQ _ i).2 (eq.symm ▸ near _ j)).elim
  · exact ((near _ i).ne eq.symm).elim
  · exact ((inQ _ j).2 (eq ▸ near _ i)).elim
  · rename_i x y
    rw [← List.getElem_eq_getD (h := i),← List.getElem_eq_getD (h := j)] at eq
    have same : (⟨x,i⟩ : Fin ws.length) = ⟨y,j⟩ :=
      List.nodup_iff_injective_getElem.mp nd eq
    exact congrArg spoke (congrArg Fin.val same)

theorem link_correct (h : Thin G S k) (m : v ∈ S) (r : Layout G (dual G S v) g f)
    (allW : ws.toFinset = neighborsIn G S v) {p : V → ℕ} (enc : Encoded G S v g f p)
    {a b : Slot} (i : valid g (ws.map p) a = true) (j : valid g (ws.map p) b = true) :
    link g (ws.map p) a b = true ↔ G.Adj (value v f ws a) (value v f ws b) := by
  have cross (x y) (u : x < ws.length) (w : y < g.length) :
      ((ws.map p).getD x 0).testBit y = true ↔ G.Adj (ws.getD x v) (f y) := by
    have eq : (ws.map p).getD x 0 = p (ws.getD x v) := by
      rw [← List.getElem_eq_getD (h := show x < (ws.map p).length by simpa using u),
        List.getElem_map,← List.getElem_eq_getD (h := u)]
    rw [eq,enc _ (spoke_mem allW u) y w,mem_neighbors,and_iff_right (r.point y w)]
  cases a <;> cases b <;> simp only [valid,List.length_map,decide_eq_true_eq] at i j
  · exact iff_of_false (by simp [link]) (fun e => e.ne rfl)
  · exact iff_of_false (by simp [link]) (mem_dual.mp (r.point _ j)).2.2
  · exact iff_of_true rfl (mem_neighbors.mp (spoke_mem allW j)).2
  · exact iff_of_false (by simp [link]) (fun e => (mem_dual.mp (r.point _ i)).2.2 e.symm)
  · exact r.edge _ i _ j
  · exact (cross _ _ j i).trans (G.adj_comm _ _)
  · exact iff_of_true rfl (mem_neighbors.mp (spoke_mem allW i)).2.symm
  · exact cross _ _ i j
  · exact iff_of_false (by simp [link])
      (neighbors_independent h.tf m (spoke_mem allW i) (spoke_mem allW j))

theorem realize (h : Thin G S k) (m : v ∈ S) (r : Layout G (dual G S v) g f)
    (n : S.card = target.length) (nd : ws.Nodup) (allW : ws.toFinset = neighborsIn G S v)
    {p : V → ℕ} (enc : Encoded G S v g f p) {order : List Slot}
    (test : matchesOrder g (ws.map p) target order = true) :
    ∃ F, Layout G S target F := by
  let pos := fun i => order.getD i root
  let F := fun i => value v f ws (pos i)
  unfold matchesOrder at test
  have each (i) (a : i < target.length) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp test i (List.mem_range.mpr a))
  have cells (i) (a : i < target.length) (j) (b : j < target.length) :
      (pos i = pos j → i = j) ∧ (target.getD i 0).testBit j = link g (ws.map p) (pos i) (pos j) := by
    have z := List.all_eq_true.mp (each i a).2 j (List.mem_range.mpr b)
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp z).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp z).2⟩
  have one (i) (a : i < target.length) : F i ∈ S :=
    point m r allW (p := p) (a := pos i) (each i a).1
  have inj (i) (a : i < target.length) (j) (b : j < target.length) (e : F i = F j) : i = j :=
    (cells i a j b).1 (injective r nd allW (each i a).1 (each j b).1 e)
  refine ⟨F,one,?_,inj,?_⟩
  · have distinct : Set.InjOn F ↑(range target.length) :=
      fun i a j b => inj i (mem_range.mp a) j (mem_range.mp b)
    have full : (range target.length).image F = S := by
      refine eq_of_subset_of_card_le ?_ ?_
      · exact image_subset_iff.mpr (fun i a => one i (mem_range.mp a))
      simp only [card_image_of_injOn distinct,card_range,n,le_refl]
    intro x u
    obtain ⟨i,a,e⟩ := mem_image.mp (full.symm ▸ u : x ∈ (range target.length).image F)
    exact ⟨i,mem_range.mp a,e⟩
  intro i a j b
  rw [(cells i a j b).2]
  exact link_correct h m r allW enc (each i a).1 (each j b).1

theorem extend (h : Thin G S (k+1)) (m : v ∈ S) (r : Layout G (dual G S v) g f)
    (n : S.card = target.length) (num : (neighborsIn G S v).card = d)
    (budget : mass G S = mass G (dual G S v) + 2*(d+t))
    {cert : List (List ℕ × List Slot)} (ok : certifies g k d t target cert = true) :
    ∃ F, Layout G S target F := by
  obtain ⟨ws,p,nd,allW,enc,found⟩ := complete h m r num budget
  unfold certifies at ok
  obtain ⟨c,_,pass⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok _ found)
  have test : matchesOrder g (ws.map p) target c.2 = true := (Bool.and_eq_true_iff.mp pass).2
  exact realize h m r n nd allW enc test

end
end Erdos151.ActiveCuts.RowMasks.CutSearch
