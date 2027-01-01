import MathProofs.HasseJump.BagLeafWeaveRule
import MathProofs.HasseJump.BagLeafInteriorTree
import MathProofs.HasseJump.BagLeafInteriorRows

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

def empty_arm (d : World c k L R) : Armed c k L R blank none none (.tip ∅) := by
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

def History (c : Config n) (pool : List (Cell n)) : Discovery.Tree (Cell n) → Prop
  | .tip u => Kids.stop ∈ (system c pool).rules u
  | .one u a => Kids.one (label a) ∈ (system c pool).rules u ∧ History c pool a
  | .two u a b => Kids.two (label a) (label b) ∈ (system c pool).rules u ∧
      History c pool a ∧ History c pool b

theorem history (b : Builds (system c pool) d v z) : History c pool z := by
  induction b with
  | old _ ih => exact ih
  | tip _ m => exact m
  | one _ m a ih => rw [History,label_eq a]; exact ⟨m,ih⟩
  | two _ m a b il ir => rw [History,label_eq a,label_eq b]; exact ⟨m,il,ir⟩

def runTree (world : World c k L R) (pool : List (Cell n)) :
    (w : Discovery.Tree (Cell n)) → History c pool w →
      Armed c k L R (label w) (project Cell.fst w) (project Cell.snd w) (localTree w)
  | .tip u, m => fire (a := .stop) (v := u) (pool := pool) world m
      (fun W h => ⟨W,mem_insert.mpr (.inl (mem_singleton.mp h)),subset_rfl⟩)
      (empty_arm world) (empty_arm world)
  | .one u a, m => fire (a := .one (label a)) (v := u) (pool := pool) world m.1
      (.refl _) (runTree world pool a m.2) (empty_arm world)
  | .two u a b, m => fire (a := .two (label a) (label b)) (v := u) (pool := pool) world m.1
      (.refl _) (runTree world pool a m.2.1) (runTree world pool b m.2.2)

def arm (world : World c k L R) (b : Builds (system c pool) d v z) :
    Armed c k L R v (project Cell.fst z) (project Cell.snd z) (localTree z) :=
  (label_eq b) ▸ runTree world pool z (history b)

theorem fitted {A : Area n} {u : Slot n} (m : Reads (some s) u)
    (p : Realizes L A k s g) (link : g.Linked) (sub : g.names ⊆ L) :
    Feed L A k u (fit L A k g (body u)) := by
  cases m with
  | on e => exact request e p link sub

def together (world : World c k L R) (hit : v ∈ roots c pool s t)
    (p : Realizes L c.first k s g) (q : Realizes R c.second k t h)
    (x : Whole c.graph L k g) (y : Whole c.graph R k h) :
    Merged c k L R v v.out.target (localTree ((scan c pool).read v)) g h := by
  have key := (mem_filter.mp hit).1
  have b : Builds (system c pool) pool.toFinset.card v ((scan c pool).read v) := read_builds key
  let a := arm world b
  have f := a.projections.first.reads
  have e := a.projections.second.reads
  rw [(mem_filter.mp hit).2.2.1] at f
  rw [(mem_filter.mp hit).2.2.2] at e
  let tr := (scan c pool).read v
  have j := fit_lift L c.first k (body (project Cell.fst tr)) x.linked
  have l := fit_lift R c.second k (body (project Cell.snd tr)) y.linked
  obtain ⟨z,hz⟩ := a.run (fitted f p x.linked x.names.le) (fitted e q y.linked y.names.le)
  exact ⟨z,by rw [hz.root,combined,combined,j.root,l.root],
    by rw [hz.names,j.names,l.names],hz.linked,hz.realizes,hz.localKeep,
    j.keeps.trans hz.first,l.keeps.trans hz.second⟩

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
