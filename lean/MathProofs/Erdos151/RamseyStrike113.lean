import MathProofs.Erdos151.RamseyTrace113
import MathProofs.Erdos151.RamseyParity104

/-! Check *all* single-edge deletions from six unrooted tables. An untouched
closed neighborhood supplies the cut, with one independent-nine exception. -/
open Finset
namespace Erdos151.Strike113
open ActiveCuts.RowMasks Trace113 Parity104

abbrev Entry := List ℕ × List ℕ × List ℕ

def tables : List Entry :=
[
    ([10605428736, 13765967872, 11995774976, 15137275904, 6448222336, 3238545536, 4841284736, 404750960, 4323303936, 10200681856, 2435334720, 4436529696, 8690657296, 2420904256, 138745120, 1233457160, 808108036, 4387570177, 36888578, 8757781552, 8925743440, 67440001, 1098934296, 2185396546, 541230372, 814485516, 1211240458, 67684485, 34677891, 2197881411, 4366303781, 545268796, 1073875290, 1577487], [9, 13, 17, 12], []),
    ([12465471488, 16509042688, 13029638272, 9202385024, 6716260416, 4301269184, 1644695600, 18351148, 5138681856, 4838728704, 302144128, 9136833568, 10822354240, 8733753888, 4448617480, 3490013188, 184715784, 1076176144, 658669570, 2214611904, 1109407888, 2417115684, 9798157104, 3271567372, 277172353, 9766209, 4698411017, 608264198, 86017298, 134482761, 13795395, 11046931, 67126070, 4208655], [10, 9, 12, 13, 15], []),
    ([15267299328, 1908424704, 14095221760, 11073552896, 7014056192, 9937096704, 5916198912, 2970689536, 1151379472, 688959496, 306747396, 8741209408, 2223064608, 4332864384, 3717122, 476929, 4466970760, 8808079440, 2256570404, 696271912, 1153450640, 322978116, 2150704162, 8591774018, 4297722498, 1076175889, 538317065, 269158917, 4431283370, 8657568466, 2182087014, 1078202521, 285286485, 545392685], [8, 11, 9, 12, 10, 13], [14, 15, 2, 3, 5, 23, 24, 25, 29]),
    ([16307978240, 15871508480, 9420439680, 9747644544, 5509349440, 276837568, 2718959664, 141557804, 1254238208, 8679141376, 9150955552, 13155701056, 1644317216, 539542304, 416296968, 6476342276, 948470280, 10806104336, 1284016130, 54992897, 5368858304, 2189438096, 2148026256, 4297408804, 6577194508, 69767490, 839254537, 17121681, 1140934694, 67187782, 269750553, 23232579, 26249235, 134671], [10, 18, 11, 14, 9], []),
    ([16575889408, 11832393856, 7256277024, 13055295552, 8640286912, 1079058564, 613449752, 538971186, 13465321472, 9178269696, 4576190592, 4303925888, 1618020368, 11291331616, 3228303888, 274925888, 2148308512, 9866085380, 4764819458, 352405768, 2416055136, 92328072, 201380898, 1210060100, 4431815186, 3556770584, 40763457, 566624265, 35423237, 134230980, 42094627, 34693127, 17042701, 140059], [10, 9, 14, 17], []),
    ([16911695872, 14109769792, 6748667936, 11349852176, 1227358344, 615514244, 307757186, 30832, 9832652800, 2886289408, 4666216448, 8637252224, 2303263872, 4389372288, 29624192, 10201867268, 5639508488, 2953578754, 235126785, 12893426256, 6459263328, 10741687344, 606099524, 1208510504, 303067154, 553913668, 1078208040, 277091090, 151192645, 37913129, 75596051, 3281421, 1647623, 2656523], [11, 16, 12, 15], [])]

def bit (g : List ℕ) (a b : ℕ) := (g.getD a 0).testBit b

def light (g : List ℕ) (i : ℕ) :=
  decide (i < g.length ∧ (support g.length (g.getD i 0)).card = 8 ∧
    63 ≤ cost g (g.getD i 0))

def intact (g : List ℕ) (a b i : ℕ) :=
  decide (i ≠ a ∧ i ≠ b ∧ bit g i a ≠ true ∧ bit g i b ≠ true)

def free (g : List ℕ) (a b : ℕ) (t : List ℕ) :=
  decide (t.toFinset.card = 9) && t.all fun x =>
    decide (x < g.length) && t.all fun y =>
      decide (bit g x y ≠ true ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a))

def test (r : Entry) :=
  let g := r.1
  r.2.1.all (light g) && (List.range g.length).all fun a =>
    (List.range g.length).all fun b =>
      !(decide (a < b) && bit g a b) || r.2.1.any (intact g a b) || free g a b r.2.2

set_option maxHeartbeats 5000000 in
theorem checked : tables.all test = true := by decide +kernel

noncomputable section
open scoped Classical
variable {A H : SimpleGraph V} {g : List ℕ} {f : ℕ → V} {a b : ℕ}

/-- A numbering of a supergraph and the one unordered pair omitted in A. -/
structure Drop (A H : SimpleGraph V) (g : List ℕ) (f : ℕ → V) (a b : ℕ) : Prop where
  layout : Layout H univ g f
  lt : a < b
  bound : b < g.length
  edge : H.Adj (f a) (f b)
  diff : ∀ x y, A.Adj x y ↔ H.Adj x y ∧ ¬ ((x = f a ∧ y = f b) ∨ (x = f b ∧ y = f a))

theorem Drop.no_nine (r : Drop A H g f a b) (h : Thin A univ 8)
    {t : List ℕ} (test : free g a b t = true) : False := by
  obtain ⟨size,all⟩ := Bool.and_eq_true_iff.mp test
  have nine := of_decide_eq_true size
  have entry (x) (i : x ∈ t.toFinset) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp all x (List.mem_toFinset.mp i))
  have lim (x) (i : x ∈ t.toFinset) : x < g.length := of_decide_eq_true (entry x i).1
  have inj : Set.InjOn f ↑t.toFinset := fun x i y j => r.layout.inj x (lim x i) y (lim y j)
  have upper := h.cap (t.toFinset.image f) (subset_univ _) (by
    intro u v i j e
    obtain ⟨x,p,rfl⟩ := mem_image.mp i
    obtain ⟨y,q,rfl⟩ := mem_image.mp j
    obtain ⟨yes,no⟩ := (r.diff _ _).mp e
    rcases of_decide_eq_true (List.all_eq_true.mp (entry x p).2 y (List.mem_toFinset.mp q))
        with z|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact z ((r.layout.edge x (lim x p) y (lim y q)).mpr yes)
    · exact no (.inl ⟨rfl,rfl⟩)
    exact no (.inr ⟨rfl,rfl⟩))
  rw [card_image_of_injOn inj,nine] at upper
  omega

theorem Drop.cut (r : Drop A H g f a b) (h : Thin A univ 8) (m : mass A univ = 262)
    {i : ℕ} (ok : light g i = true) (safe : intact g a b i = true) :
    deg A (f i) = 8 ∧ mass A (dual A univ (f i)) ≤ 136 := by
  obtain ⟨lt,size,price⟩ := of_decide_eq_true ok
  obtain ⟨xa,xb,na,nb⟩ := of_decide_eq_true safe
  have al := lt_trans r.lt r.bound
  have same (x) (p : x ≠ f a) (q : x ≠ f b) :
      neighborsIn A univ x = neighborsIn H univ x := by
    ext y
    simp [mem_neighbors,r.diff,p,q]
  have eq := same (f i) (fun e => xa (r.layout.inj i lt _ al e))
    (fun e => xb (r.layout.inj i lt _ r.bound e))
  have code : Codes f g.length (g.getD i 0) (neighborsIn H univ (f i)) := by
    intro j l
    simp only [mem_neighbors,mem_univ,true_and,r.layout.edge i lt j l]
  constructor
  · rw [deg,eq,← Trace113.size_eq r.layout (subset_univ _) code]
    exact size
  have total : rowsum A univ (f i) = cost g (g.getD i 0) := by
    rw [cost_eq r.layout (subset_univ _) code,rowsum,eq,links]
    apply sum_congr rfl
    intro x j
    have p : x ≠ f a := fun e => na ((code a al).mpr (e ▸ j))
    have q : x ≠ f b := fun e => nb ((code b r.bound).mpr (e ▸ j))
    rw [same x p q]
  have := h.mass_split (mem_univ (f i))
  omega

def Covered (A : SimpleGraph V) : Prop :=
  ∃ r ∈ tables, ∃ H f a b, Drop A H r.1 f a b

theorem hit (h : Thin A univ 8) (m : mass A univ = 262) (c : Covered A) :
    ∃ u, deg A u = 8 ∧ mass A (dual A univ u) ≤ 136 := by
  obtain ⟨r,v,H,f,a,b,d⟩ := c
  obtain ⟨ok,all⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked r v)
  have row := List.all_eq_true.mp all a (List.mem_range.mpr (lt_trans d.lt d.bound))
  have e := List.all_eq_true.mp row b (List.mem_range.mpr d.bound)
  have z : bit r.1 a b = true := (d.layout.edge a (lt_trans d.lt d.bound) b d.bound).mpr d.edge
  rw [decide_eq_true d.lt,z] at e
  change (r.2.1.any (intact r.1 a b) || free r.1 a b r.2.2) = true at e
  rcases Bool.or_eq_true_iff.mp e with w|w
  · obtain ⟨i,j,t⟩ := List.any_eq_true.mp w
    exact ⟨f i,d.cut h m (List.all_eq_true.mp ok i j) t⟩
  exact (d.no_nine h w).elim

end
end Erdos151.Strike113
