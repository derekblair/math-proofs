import MathProofs.HasseJump.ExpressionCorePruneCost
import MathProofs.HasseJump.ExpressionCoreReduction

/-! # Polynomial minimum-palette synthesis on recursively prunable orders

The three-colour construction uses at most five operations per name
plus the seed. The existing cutoff supplies the exact smaller palettes.
-/

namespace HasseJump.Clique.Search.Cores.Prune
open HasseTreedepth Param Finset
open Slots.Syntax (Source source)
open LocalSupports (PresentsAt)
open Profiles (target width)

variable (d : Bool) (p : Poset)

def raw : Source := (3,p.code.N,(build d p (plan d p)).2)

theorem raw_spec (h : passes d p = true) :
    ∃ t : Woods.Tree (Fin p.code.N), t.Presents d (target d p) ∧
      raw d p = source t ∧ t.nodes ≤ 5*p.code.N + 1 := by
  obtain ⟨xs,eq,nd,all,thin⟩ := listed d p h
  obtain ⟨t,a⟩ := rebuild nd thin
  have len : xs.length = p.code.N := by
    rw [passes,decide_eq_true_eq,← eq,List.length_map] at h
    exact h
  refine ⟨t,⟨a.valid,fun x => (a.mem x).mpr (all x),
    fun x y => a.arcs x (all x) y (all y)⟩,?_,?_⟩
  · rw [raw,plan,h,Bool.cond_true,← eq,a.code] <;> rfl
  · exact a.size.trans (by rw [len])

theorem three (h : passes d p = true) : width d p ≤ 3 := by
  obtain ⟨t,ok,_⟩ := raw_spec d p h
  exact ((Profiles.original_spec d p).2.1 _).mp ⟨t,ok⟩

def choose := bif Two.test 4 0 p then Two.discover 4 0 d p else raw d p

def screen : Bool × Source := (passes d p,choose d p)

theorem minimum (h : passes d p = true) : PresentsAt d p (choose d p) (width d p) := by
  rw [choose]
  cases test : Two.test 4 0 p with
  | true =>
    obtain ⟨k,t,ok,e⟩ := Two.discover_spec 4 0 d p
    have le := Two.exact_of_test 4 0 d p test
    rw [e] at le
    change k = width d p at le
    subst k
    exact ⟨t,ok,e⟩
  | false =>
    have eq := Nat.le_antisymm (three d p h) (Two.lower 4 0 d p le_rfl test)
    obtain ⟨t,ok,e,_⟩ := raw_spec d p h
    rw [eq]
    exact ⟨t,ok,e⟩

theorem sound : Sound d (screen d) := fun q => minimum d q

theorem pts_raw {M : CostModel} : PTS M (raw d) :=
  (PTS.const 3).pair ((pts_posetCode.comp pts_N).pair (pts_build d).snd')

theorem pts_screen {M : CostModel} : PTS M (screen d) :=
  (pts_passes d).pair (PTS.cond' (Two.pts_test 4 0) (Two.pts_discover 4 0 d) (pts_raw d))

theorem forget (h : passes true p = true) : passes false p = true := by
  apply (passes_iff false p).mpr
  intro s hs
  obtain ⟨x,hx,leaf | ⟨u,hu,ne,tw⟩⟩ := (passes_iff true p).mp h s hs
  · exact ⟨x,hx,.inl leaf⟩
  refine ⟨x,hx,.inr ⟨u,hu,ne,fun y hy => ?_⟩⟩
  obtain ⟨out,inc⟩ := tw y hy
  exact ⟨or_congr out inc,or_congr inc out⟩

/-- A height-two chain graph has linearly ordered predecessor sets. -/
def Ferrers :=
  (∀ x y z, p.code.rel x y → p.code.rel y z → False) ∧
    ∀ a b, (∀ x, p.code.rel x a → p.code.rel x b) ∨
      (∀ x, p.code.rel x b → p.code.rel x a)

private theorem nested (h : Ferrers p) : Hereditary true p := by
  intro s hs
  let pred := fun v => s.filter fun x => p.code.rel x v
  let sinks := s.filter fun v => (pred v).Nonempty
  have spec (v) : v ∈ sinks ↔ v ∈ s ∧ (pred v).Nonempty := mem_filter
  have arc_iff (x y) : target true p x y ↔ p.code.rel x y :=
    ⟨fun e => e.1,fun r => ⟨r,fun z => h.1 x z y⟩⟩
  by_cases empty : ¬sinks.Nonempty
  · obtain ⟨v,hv⟩ := hs
    have no (a) (ha : a ∈ s) (b) (hb : b ∈ s) (r : p.code.rel a b) : False :=
      empty ⟨b,(spec b).mpr ⟨hb,a,mem_filter.mpr ⟨ha,r⟩⟩⟩
    refine ⟨v,hv,.inl ?_⟩
    intro y hy z _ e _
    rcases e with a | a
    · exact (no v hv y hy a.1).elim
    · exact (no y hy v hv a.1).elim
  obtain ⟨v,hv,least⟩ := exists_min_image sinks (fun x => (pred x).card) (not_not.mp empty)
  obtain ⟨m,w,hw⟩ := (spec v).mp hv
  have inc := (mem_filter.mp hw).2
  have incoming (x) (hx : x ∈ s) (e : HasseAdj p.code.rel v x) : x ∈ pred v := by
    rcases e with a | a
    · exact (h.1 w v x inc a.1).elim
    · exact mem_filter.mpr ⟨hx,a.1⟩
  by_cases few : ∀ x ∈ pred v, ∀ y ∈ pred v, x = y
  · exact ⟨v,m,.inl fun x hx y hy a b => few x (incoming x hx a) y (incoming y hy b)⟩
  push Not at few
  obtain ⟨x,hx,y,hy,ne⟩ := few
  obtain ⟨mx,rx⟩ := mem_filter.mp hx
  obtain ⟨my,ry⟩ := mem_filter.mp hy
  refine ⟨x,mx,.inr ⟨y,my,ne,fun z hz => ?_⟩⟩
  have sub (a) (ha : a ∈ s) (r : p.code.rel a z) : pred v ⊆ pred z := by
    have pos : z ∈ sinks := (spec z).mpr ⟨hz,a,mem_filter.mpr ⟨ha,r⟩⟩
    rcases h.2 v z with l | l
    · exact fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).1,l b (mem_filter.mp hb).2⟩
    · have le : pred z ⊆ pred v := fun b hb =>
        mem_filter.mpr ⟨(mem_filter.mp hb).1,l b (mem_filter.mp hb).2⟩
      rw [Finset.eq_of_subset_of_card_le le (least z pos)]
  simp only [arc_iff]
  exact ⟨⟨fun r => (mem_filter.mp (sub x mx r hy)).2,fun r => (mem_filter.mp (sub y my r hx)).2⟩,
    iff_of_false (fun r => h.1 z x v r rx) (fun r => h.1 z y v r ry)⟩

theorem ferrers (h : Ferrers p) : passes d p = true := by
  have hit := (passes_iff true p).mpr (nested p h)
  cases d
  · exact forget p hit
  · exact hit

theorem ferrers_minimum (h : Ferrers p) : PresentsAt d p (choose d p) (width d p) :=
  minimum d p (ferrers d p h)

end HasseJump.Clique.Search.Cores.Prune
