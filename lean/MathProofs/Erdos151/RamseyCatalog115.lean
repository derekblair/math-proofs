import MathProofs.Erdos151.RamseyCatalog113
import MathProofs.Erdos151.RamseyCutNumbering

/-! Separate the 25-vertex input from the reconstruction of a maximal
extension on 34 vertices. A tuple of eight maximal rows may be discarded
if any independent set has too many misses. A record gives either a
nine-set or a permutation. -/
open Finset
namespace Erdos151.Catalog115
open Envelope113 Catalog113 ActiveCuts RowMasks CutSearch

inductive Kind where
  | reject
  | regular
  | exception

structure Record where
  table : List ℕ
  pack : List ℕ
  edges : ℕ
  kind : Kind
  target : List ℕ
  order : List Slot

def check (r : Record) : Bool :=
  match r.kind with
  | .reject =>
    decide (r.order.toFinset.card = 9) && r.order.all fun a =>
      CutSearch.valid r.table r.pack a && r.order.all fun b => !link r.table r.pack a b
  | .regular =>
    decide (r.target ∈ good ∧ r.target.length = 34) &&
      matchesOrder r.table r.pack r.target r.order
  | .exception =>
    decide (r.edges = 132 ∧ r.target ∈ special.map Prod.fst ∧ r.target.length = 34) &&
      matchesOrder r.table r.pack r.target r.order

def packs (g : List ℕ) (t : ℕ) :=
  chooseRows 7 8 t ((rows g).map (pick g 7))

noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048

/-- Give a cut layout on which each pairwise candidate is listed or fails
a subset test. No outer graph or numbering appears in this input. -/
def Local (rs : List Record) : Prop :=
  ∀ (G : SimpleGraph P) (Q : Finset P) (c : ℕ), Thin G Q 7 → Q.card = 25 →
    (c = 67 ∨ c = 68) → mass G Q = 2*c →
    ∃ g f, Layout G Q g f ∧ ∀ t, 121 ≤ c+t → t ≤ 56 → ∀ xs ∈ packs g t,
      respects g 7 xs = false ∨ ∃ r ∈ rs, r.table = g ∧ r.pack = xs ∧ r.edges = c+8+t

variable {H : SimpleGraph P} {v w : P}

private theorem extend_one (h : Thin H univ 8)
    (mx : Maximal (Frame v (neighborsIn H univ v) (dual H univ v)
      (neighborsIn H (dual H univ v))) H)
    (i : w ∈ neighborsIn H univ v) {b : P} (j : b ∈ dual H univ v)
    (fail : ¬ ∃ z, H.Adj w z ∧ H.Adj b z) : H.Adj w b := by
  have vw := (mem_neighbors.mp i).2
  have nb := (mem_dual.mp j).2
  have ab : w ≠ b := fun e => nb.2 (e ▸ vw)
  let B : SimpleGraph P := {
    Adj x y := H.Adj x y ∨ (x = w ∧ y = b) ∨ (x = b ∧ y = w)
    symm := ⟨fun _ _ e => e.imp SimpleGraph.Adj.symm
      (fun e => e.elim (fun p => .inr p.symm) (fun p => .inl p.symm))⟩
    loopless := ⟨fun x e => by
      change H.Adj x x ∨ _ at e
      rcases e with m | ⟨r,s⟩ | ⟨r,s⟩
      · exact m.ne rfl
      · exact ab (r.symm.trans s)
      · exact ab (s.symm.trans r)⟩ }
  have cut {x y z : P} (e : B.Adj x y) (f : B.Adj x z) (g : B.Adj y z) : H.Adj x y := by
    rcases e with ok | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ok
    · have n := f.ne
      have o := g.ne
      rcases f with r|r|r <;> rcases g with s|s|s
      · exact (fail ⟨_,r,s⟩).elim
      all_goals grind
    · have n := f.ne
      have o := g.ne
      rcases f with r|r|r <;> rcases g with s|s|s
      · exact (fail ⟨_,s,r⟩).elim
      all_goals grind
  have bigger : H ≤ B := fun _ _ e => .inl e
  have frame : Frame v (neighborsIn H univ v) (dual H univ v)
      (neighborsIn H (dual H univ v)) B := by
    refine ⟨fun _ _ _ x y z xy xz yz =>
      h.tf x y z (cut xy xz yz) (cut xz xy yz.symm) (cut yz xy.symm xz.symm),?_,?_⟩
    · ext y
      rw [mem_neighbors,mem_neighbors]
      refine and_congr_right fun _ => ⟨?_,fun e => bigger e⟩
      rintro (e|⟨a,_⟩|⟨a,_⟩)
      · exact e
      · exact (vw.ne a).elim
      exact (nb.1 a.symm).elim
    intro x m
    ext y
    rw [mem_neighbors,mem_neighbors]
    refine and_congr_right fun n => ⟨?_,fun e => bigger e⟩
    rintro (e|⟨a,_⟩|⟨_,a⟩)
    · exact e
    · exact ((mem_dual.mp m).2.2 (a.symm ▸ vw)).elim
    exact ((mem_dual.mp n).2.2 (a.symm ▸ vw)).elim
  exact mx.2 frame bigger (show B.Adj w b from .inr (.inl ⟨rfl,rfl⟩))

theorem maximal_row (h : Thin H univ 8)
    (mx : Maximal (Frame v (neighborsIn H univ v) (dual H univ v)
      (neighborsIn H (dual H univ v))) H)
    (i : w ∈ neighborsIn H univ v) :
    MaxRow H (dual H univ v) (neighborsIn H (dual H univ v) w) := by
  refine ⟨⟨filter_subset _ _, (neighbors_independent h.tf (mem_univ w)).subset
    (filter_subset_filter _ (subset_univ _))⟩,?_⟩
  intro J data sub b m
  refine mem_neighbors.mpr ⟨data.1 m,extend_one h mx i (data.1 m) ?_⟩
  rintro ⟨z,wz,bz⟩
  have ne : z ≠ v := by
    rintro rfl
    exact (mem_dual.mp (data.1 m)).2.2 bz.symm
  have row : z ∈ neighborsIn H (dual H univ v) w := by
    have far : ¬ H.Adj v z := h.tf (mem_univ w) (mem_univ v) (mem_univ z)
      (mem_neighbors.mp i).2.symm wz
    exact mem_neighbors.mpr ⟨mem_dual.mpr ⟨mem_univ _,ne,far⟩,wz⟩
  exact data.2 m (sub row) bz

variable {g : List ℕ} {f : ℕ → P} {t : ℕ}

theorem pack_of_maximal (h : Thin H univ 8)
    (mx : Maximal (Frame v (neighborsIn H univ v) (dual H univ v)
      (neighborsIn H (dual H univ v))) H)
    (d : (neighborsIn H univ v).card = 8)
    (r : Layout H (dual H univ v) g f)
    (budget : mass H univ = mass H (dual H univ v) + 2*(8+t)) :
    ∃ (ws : List P) (bits : P → ℕ), ws.Nodup ∧
      @List.toFinset _ (fun a b => Classical.propDecidable (a = b)) ws = neighborsIn H univ v ∧
      Encoded H univ v g f bits ∧ ws.map bits ∈ packs g t := by
  have m := mem_univ v
  have one (u) (i : u ∈ neighborsIn H univ v) :=
    walk_complete (maxOnly := true) r (maximal_row h mx i).1 (fun _ => maximal_row h mx i)
      (le_refl _) (initial H (dual H univ v) f _) (empty_subset _) (by intro j l a; omega)
  choose! z mem code size using one
  let p := fun u => pick g 7 (z u)
  let bits := fun u => (p u).bits
  have enc : Encoded H univ v g f bits := code
  have cover : CoversRows H univ v g f bits := fun u i => ⟨_,Subset.rfl,enc u i⟩
  have cost (u) (i : u ∈ neighborsIn H univ v) : (p u).size + 1 =
      (neighborsIn H univ u).card := by
    change (z u).2 + 1 = _
    rw [← size u i]
    exact h.row_size m i
  have total : (∑ u ∈ neighborsIn H univ v, (p u).size) = t := by
    have eq := sum_congr rfl cost
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,d,← rowsum] at eq
    have := h.mass_split m
    omega
  have bound (u) (i : u ∈ neighborsIn H univ v) : (p u).size ≤ 7 := by
    have := cost u i
    have := h.deg (mem_univ u)
    omega
  obtain ⟨ws,nd,allW,ok⟩ := chooseRows_complete p d total
    (pool := (rows g).map (pick g 7)) (fun u i => List.mem_map.mpr ⟨z u,mem u i,rfl⟩)
    bound (disjoint_hits h m r cover)
  exact ⟨ws,bits,nd,allW,enc,ok⟩

variable {ws : List P} {bits : P → ℕ}

private theorem nine (h : Thin H univ 8) (r : Layout H (dual H univ v) g f)
    (nd : ws.Nodup)
    (allW : @List.toFinset _ (fun a b => Classical.propDecidable (a = b)) ws =
      neighborsIn H univ v)
    (enc : Encoded H univ v g f bits) {s : List Slot}
    (n : s.toFinset.card = 9)
    (ok : (s.all fun a => CutSearch.valid g (ws.map bits) a &&
      s.all fun b => !link g (ws.map bits) a b) = true) : False := by
  have each (a) (i : a ∈ s.toFinset) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok a (List.mem_toFinset.mp i))
  have inj : Set.InjOn (value v f ws) ↑s.toFinset := by
    intro a i b j
    exact CutSearch.injective r nd allW (each a i).1 (each b j).1
  have cap := h.cap (s.toFinset.image (value v f ws)) (subset_univ _) (by
    intro x y i j e
    obtain ⟨a,p,rfl⟩ := mem_image.mp i
    obtain ⟨b,q,rfl⟩ := mem_image.mp j
    have yes := (link_correct h (mem_univ v) r allW enc (each a p).1 (each b q).1).mpr e
    have no := List.all_eq_true.mp (each a p).2 b (List.mem_toFinset.mp q)
    simp [yes] at no)
  rw [card_image_of_injOn inj,n] at cap
  omega

theorem numbered {target : List ℕ} (n : target.length = 34)
    (r : Layout H univ target f) : Numbered H target := by
  have lt (i : P) : i.val < target.length := n.symm ▸ i.isLt
  let F := fun i : P => f i.val
  have inj : Function.Injective F :=
    fun i j e => Fin.ext (r.inj _ (lt i) _ (lt j) e)
  refine ⟨Equiv.ofBijective F (Finite.injective_iff_bijective.mp inj),?_⟩
  intro i j
  exact (r.edge _ (lt i) _ (lt j)).symm

def Classified (A : SimpleGraph P) : Prop :=
  (∃ g ∈ good, Numbered A g) ∨ (mass A univ = 264 ∧ ∃ t ∈ special, Numbered A t.1)

theorem sound (h : Thin H univ 8) (r : Layout H (dual H univ v) g f)
    (nd : ws.Nodup)
    (allW : @List.toFinset _ (fun a b => Classical.propDecidable (a = b)) ws =
      neighborsIn H univ v)
    (enc : Encoded H univ v g f bits) (a : Record)
    (ok : check a = true) (tab : a.table = g) (eq : a.pack = ws.map bits)
    (m : mass H univ = 2*a.edges) : Classified H := by
  have get (n : a.target.length = 34)
      (yes : matchesOrder g (ws.map bits) a.target a.order = true) :
      Numbered H a.target := by
    obtain ⟨_,full⟩ := realize h (mem_univ v) r (by rw [n,card_univ,Fintype.card_fin])
      nd allW enc yes
    exact numbered n full
  unfold check at ok
  rw [tab,eq] at ok
  cases e : a.kind <;> rw [e] at ok
  · obtain ⟨sz,test⟩ := Bool.and_eq_true_iff.mp ok
    exact (nine h r nd allW enc (of_decide_eq_true sz) test).elim
  · obtain ⟨size,test⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨mem,n⟩ := of_decide_eq_true size
    exact .inl ⟨_,mem,get n test⟩
  obtain ⟨size,test⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨edges,mem,n⟩ := of_decide_eq_true size
  obtain ⟨z,j,heq⟩ := List.mem_map.mp mem
  exact .inr ⟨by omega,z,j,by rw [heq]; exact get n test⟩

theorem transfer {rs : List Record} (ok : rs.all check = true)
    (localCover : Local rs) : Catalog113.Cover := by
  intro H v h d T cut mx lo
  have m := mem_univ v
  have n := dual_size (G := H) m
  rw [card_univ,Fintype.card_fin] at n
  have size : T.card = 25 := by dsimp only [T]; omega
  have bound := h.rowsum_le v
  rw [d] at bound
  have split : mass H T + 2 * rowsum H univ v = mass H univ := h.mass_split m
  obtain ⟨c,ce⟩ := mass_even H T
  let b := rowsum H univ v - 8
  have budget : mass H univ = mass H T + 2*(8+b) := by unfold b; omega
  have upper : b ≤ 56 := by unfold b; omega
  obtain ⟨g,f,r,all⟩ := localCover H T c (h.away m) size (by omega) ce
  obtain ⟨ws,p,nd,allW,enc,candidate⟩ := pack_of_maximal h mx d r budget
  rcases all b (by omega) upper _ candidate with no | ⟨a,i,s,u,k⟩
  · have yes := respects_rows h m r (bits := p) (fun u j => ⟨_,Subset.rfl,enc u j⟩) nd allW
    exact (Bool.false_ne_true (no.symm.trans yes)).elim
  exact sound h r nd allW enc a (List.all_eq_true.mp ok a i) s u (by omega)

end
end Erdos151.Catalog115
