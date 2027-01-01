import MathProofs.HasseJump.BagLeafWeaveRule
import MathProofs.HasseJump.BagLeafInteriorTree

/-! # The complete local read has one joint realization -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide Discovery

variable {n k d : ℕ} {L R : Area n} {c : Config n} {v : Cell n}
  {g h : GuideTree n} {pool : List (Cell n)} {s t : Target n}
  {z : Discovery.Tree (Cell n)}

theorem nil_feed {A : Area n} (m : Feed L A k none g) :
    g.bag = ∅ ∧ g.names ∩ A = ∅ := by
  obtain ⟨_,e,l,_⟩ := mem_filter.mp (supplied_choice m.1)
  have off : g.bag \ A = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero l)
  change g.bag ∩ A = ∅ at e
  exact ⟨by rw [← sdiff_union_inter g.bag A,off,e,empty_union],boundary m.1⟩

theorem empty_arm (d : World c k L R) : Armed c k L R blank none none (.tip ∅) := by
  have charge : Charges c blank := by
    refine ⟨Nat.zero_le _,by simp [blank],by simp [blank],?_⟩
    intro _
    simp [blank,Slack.Head.target,amountOut,rounded,raw,load,Slack.roundUp]
  refine ⟨no_projection c k,subset_rfl,empty_subset _,charge,?_⟩
  intro g h fg fh
  obtain ⟨rg,ng⟩ := nil_feed fg
  obtain ⟨rh,nh⟩ := nil_feed fh
  have gl : g.names ∩ c.localBag ⊆ ∅ :=
    (subset_inter inter_subset_left ((inter_subset_inter fg.2.2 subset_rfl).trans d.left)).trans ng.le
  have hr : h.names ∩ c.localBag ⊆ ∅ :=
    (subset_inter inter_subset_left ((inter_subset_inter fh.2.2 subset_rfl).trans d.right)).trans nh.le
  have gate : Gate ∅ g h :=
    ⟨inter_subset_left,inter_subset_left,(subset_inter inter_subset_left
      ((inter_subset_inter fg.2.2 fh.2.2).trans d.apart)).trans gl⟩
  have choice : (∅ : Area n) ∈ choices ((L ∪ c.localBag) ∪ R) c.outgoing k ∅ 0 := by
    simp [choices]
  obtain ⟨w,m,j⟩ := mount_none choice
    ⟨small fg.1,(inter_subset_inter subset_rfl d.out).trans gl⟩
    ⟨small fh.1,(inter_subset_inter subset_rfl d.out).trans hr⟩ fg.2.1 fh.2.1 gate
  refine ⟨w,by simp [m.bag,combined,blank,rg,rh],by simp [m.names,blank],
    m.linked,j,?_,m.left,m.right⟩
  exact fun _ e => ⟨w.bag,by cases w <;> simp [GuideTree.bag,GuideTree.bags],
    by rw [show _ = (∅ : Area n) from mem_singleton.mp e]; exact empty_subset _⟩

theorem arm (world : World c k L R) (b : Builds (system c pool) d v z) :
    Armed c k L R v (project Cell.fst z) (project Cell.snd z) (localTree z) := by
  induction b with
  | old _ ih => exact ih
  | tip _ m =>
    refine fire world m ?_ (empty_arm world) (empty_arm world)
    intro W h
    exact ⟨W,mem_insert.mpr (.inl (mem_singleton.mp h)),subset_rfl⟩
  | one _ m _ ih => exact fire world m (.refl _) ih (empty_arm world)
  | two _ m _ _ il ir => exact fire world m (.refl _) il ir

theorem together (world : World c k L R) (hit : v ∈ roots c pool s t)
    (p : Realizes L c.first k s g) (q : Realizes R c.second k t h)
    (x : Whole c.graph L k g) (y : Whole c.graph R k h) :
    Merged c k L R v v.out.target (localTree ((scan c pool).read v)) g h := by
  obtain ⟨key,_⟩ := mem_filter.mp hit
  have b : Builds (system c pool) pool.toFinset.card v ((scan c pool).read v) := read_builds key
  have a := arm world b
  obtain ⟨_,_,_,u,w,e,f⟩ := replay hit
  obtain ⟨g',m,j,_⟩ := lift_supply e p x.linked
  obtain ⟨h',r,l,_⟩ := lift_supply f q y.linked
  rw [u,w] at a
  obtain ⟨z,hz⟩ := a.run (g := g') (h := h')
    ⟨m,j.linked,(j.names.trans x.names).le⟩ ⟨r,l.linked,(l.names.trans y.names).le⟩
  exact ⟨z,by rw [hz.root,combined,combined,j.root,l.root],
    by rw [hz.names,j.names,l.names],hz.linked,hz.realizes,hz.localKeep,
    j.keeps.trans hz.first,l.keeps.trans hz.second⟩

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
