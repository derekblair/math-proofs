import MathProofs.HasseJump.BagLeafManyRespond
import MathProofs.HasseJump.BagLeafManyRose
import MathProofs.HasseJump.BagLeafManyBudget

/-! # Exact width decisions on linked guides of arbitrary degree -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many.Converse
open Finset Guide Interior Interior.Weave Slack Discovery

open Select

variable {m n k : ℕ} {G : Fin n → Fin n → Bool} {D S : Area n}
  {c : Scan m n} {g : GuideTree n} {d : Rose n}

def directoryConfig (G : Fin n → Fin n → Bool) (k : ℕ) (D S : Area n) : Config n :=
  ⟨G,D,∅,∅,S,Price.price G D S,k+1⟩

def outputs (G : Fin n → Fin n → Bool) (k : ℕ) (D S : Area n) :=
  alphabet (directoryConfig G k D S)

theorem generate_area (c : Config n) (U : Area n) (d : ℕ) :
    Edit.generate {c with localBag := U} d = Edit.generate c d := by
  induction d with
  | zero => funext C i; rfl
  | succ d ih =>
    funext C i
    cases i with
    | zero => rfl
    | succ j =>
      rw [Edit.generate,Edit.generate,ih]
      rfl

theorem outputs_eq (prices : Priced c) :
    outputs c.graph c.k c.site.total c.site.out = alphabet (config c) := by
  have eq : directoryConfig c.graph c.k c.site.total c.site.out =
      {config c with localBag := c.site.total} := by
    unfold directoryConfig config
    rw [show c.price = _ from prices]
  rw [outputs,eq,alphabet,alphabet,Edit.heads,Edit.heads,generate_area]

theorem at_node (sym : ∀ i j, c.graph i j = c.graph j i) (prices : Priced c)
    (f : Fatness.Feasible c.graph c.k g) (good : ∀ W ∈ g.bags, OpenLinked c.graph W)
    (L : Fin m → List (Target n))
    (inputs : ∀ i, ∃ s ∈ L i, Raises s (incoming c g i)) :
    ∃ t ∈ offers c (outputs c.graph c.k c.site.total c.site.out) L,
      Raises t (outgoing c g) := by
  choose s a le using inputs
  have h := answers sym prices (valid_global f.1 f.2.1 f.2.2.1) good f.2.2.2
  obtain ⟨v,⟨_,pool,ok,run⟩,_,seen,slots,up⟩ :=
    h (fun i => some (s i)) (fun i => .on (le i))
  rw [f.2.1,univ_inter] at seen
  rw [outputs_eq prices]
  refine ⟨v.head.target,mem_offers.mpr ⟨s,rowOf v,a,mem_solve.mpr ⟨pool,ok,?_⟩,rfl⟩,up⟩
  exact mem_filter.mpr ⟨run pool (fun _ h => h),seen,fun i => congrFun slots i⟩

def network (G : Fin n → Fin n → Bool) (k : ℕ) (d : Rose n) (S : Area n)
    (link : d.Linked) (cov : d.Covers G) (sub : S ⊆ d.bag) :=
  Rose.build G k (Price.price G) (outputs G k) d S link cov sub

theorem available (sym : ∀ i j, G i j = G j i)
    (f : Fatness.Feasible G k g) (good : ∀ W ∈ g.bags, OpenLinked G W)
    (link : d.Linked) (cov : d.Covers G) (sub : S ⊆ d.bag) :
    ∃ t ∈ records (network G k d S link cov sub), Raises t (targetAt k d.names S g) := by
  unfold network
  induction d generalizing S with
  | node U kids ih =>
    rw [Rose.build]
    exact at_node (c := ⟨Rose.site link sub,G,k,Price.price G (Rose.node U kids).names S⟩)
      sym rfl f good (fun i => Many.records (Rose.build G k (Price.price G) (outputs G k)
        (kids i) ((kids i).names ∩ U) (link.1 i) (cov.child link i) (link.2.1 i))) fun i => ih i (link.1 i) (cov.child link i) (link.2.1 i)

def decideWidth (k : ℕ) (sym : ∀ i j, G i j = G j i)
    (link : d.Linked) (cov : d.Covers G) :=
  Many.search sym (network G k d ∅ link cov (empty_subset _))

theorem exact_width (k : ℕ) (sym : ∀ i j, G i j = G j i)
    (link : d.Linked) (cov : d.Covers G) (all : d.names = univ) :
    (decideWidth k sym link cov).isSome = true ↔ TreewidthLE (fun i j => G i j = true) k := by
  rw [decideWidth,Many.search_iff]
  constructor
  · rintro ⟨t,h⟩
    have a := (read sym _ t ((records_iff _).mpr h)).2.1
    obtain ⟨T,_⟩ := GuideTree.decomposition (R := fun i j => G i j = true)
      (fun _ _ e => e) a.linked (a.names.trans all) a.cover a.small
    exact ⟨T⟩
  intro width
  obtain ⟨g,f,l⟩ := Fatness.all_openLinked (k := k) sym
    (Fatness.from_treewidth (fun _ _ e => e) width)
  obtain ⟨t,m,_⟩ := available sym f l link cov (empty_subset _)
  exact ⟨t,(records_iff _).mp m⟩

end HasseJump.Frontier.Detour.Leaf.Port.Many.Converse
