import URMGraphSafety
import MathProofs.URMTreewidth.NiceTD

namespace URMForestLift.Reduction.Graph
open URMTreewidth Piece
variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {M : Finset (Sym2 V)} {r : V → ℚ} {t : ℕ} {td : NiceTD V}

/-- Original occurrence names and the same ranks at every node. A
matching edge whose instruction is outside this subtree is not yet
present, even when both endpoints are active in its bag. -/
def Full (M : Finset (Sym2 V)) (r : V → ℚ) (td : NiceTD V) :=
  ∃ s, On ends (data M r).weight (live td.introEdges (satVerts M)) s ∧
    Valid ends (satVerts M) (flag M) r td.introEdges td.allVerts td.bag s

theorem touch (e : Sym2 V) (x : V) :
    Touch (data M r) e x ↔ x ∈ e := by
  change ((ends e).1 = x ∨ (ends e).2 = x) ↔ _
  have h : x ∈ e ↔ x = (ends e).1 ∨ x = (ends e).2 := by
    rw [← Sym2.mem_iff,pair]
  rw [h]
  exact or_congr eq_comm eq_comm

theorem valid_of_safe (matching : IsMatching G M) (ranks : Agrees M r)
    {O : Set (Sym2 V)} (ctx : td.CtxValid G O)
    (all : G.edgeSet ⊆ (↑td.introEdges : Set (Sym2 V)) ∪ O)
    {s : Sym2 V → Prop} (safe : Safe (data M r) (live td.introEdges (satVerts M)) s) :
    Valid ends (satVerts M) (flag M) r td.introEdges td.allVerts td.bag s := by
  have fits : Fits (data M r) (live td.introEdges (satVerts M))
      ((↑td.allVerts : Set V) ∩ ↑(satVerts M)) ((↑td.bag : Set V) ∩ ↑(satVerts M)) := by
    constructor
    · intro e _ sel
      exact ranks.at_ends ((chosen _ _ _).mp sel)
    · intro x i _ si ti j _ sj tj
      exact matching.eq_of_mem_mem ((chosen _ _ _).mp si) ((chosen _ _ _).mp sj)
        ((touch i x).mp ti) ((touch j x).mp tj)
    · rintro x ⟨hx,active⟩ out
      obtain ⟨y,hm,_⟩ := matching.exists_partner active
      have located : s(x,y) ∈ td.introEdges ∨ s(x,y) ∈ O := all (matching.1 _ hm)
      have here : s(x,y) ∈ td.introEdges :=
        located.resolve_right (fun he => out ⟨ctx.boundary x y he hx,active⟩)
      exact ⟨_,⟨here,saturated hm⟩,(chosen M r _).mpr hm,(touch (M := M) (r := r) s(x,y) x).mpr (by simp)⟩
  exact ⟨fun i hi sel => ⟨hi,saturated (of_decide_eq_true sel)⟩,fits,safe⟩

theorem valid_of_cert (cert : IsRankCert G M r) (h : td.SubtreeValid G t)
    {O : Set (Sym2 V)} (ctx : td.CtxValid G O)
    (all : G.edgeSet ⊆ (↑td.introEdges : Set (Sym2 V)) ∪ O)
    {s : Sym2 V → Prop} (run : On ends (data M r).weight (live td.introEdges (satVerts M)) s) :
    Valid ends (satVerts M) (flag M) r td.introEdges td.allVerts td.bag s := by
  apply valid_of_safe cert.1 cert.2.1 ctx all
  have ranks : Agrees M r := cert.2.1
  obtain ⟨_,g,ok⟩ := (pass_iff cert.1 ranks).mpr cert
  refine childSafe (data M r) ?_ run g ok
  exact fun _ he => ⟨NiceTD.introEdges_subset_edgeSet h he.1,he.2⟩

def nodes : NiceTD V → List (NiceTD V)
  | .leaf => [.leaf]
  | .introV x c => .introV x c :: nodes c
  | .forgetV x c => .forgetV x c :: nodes c
  | .introE x y c => .introE x y c :: nodes c
  | .join l d => .join l d :: (nodes l ++ nodes d)

theorem full_at (cert : IsRankCert G M r) (h : td.SubtreeValid G t)
    {O : Set (Sym2 V)} (ctx : td.CtxValid G O)
    (all : G.edgeSet ⊆ (↑td.introEdges : Set (Sym2 V)) ∪ O) : Full M r td := by
  obtain ⟨s,run⟩ := finite_run ends (data M r).weight (live td.introEdges (satVerts M))
  exact ⟨s,run,valid_of_cert cert h ctx all run⟩

theorem descend (cert : IsRankCert G M r) (h : td.SubtreeValid G t)
    {O : Set (Sym2 V)} (ctx : td.CtxValid G O)
    (all : G.edgeSet ⊆ (↑td.introEdges : Set (Sym2 V)) ∪ O) :
    ∀ c ∈ nodes td, Full M r c := by
  induction td generalizing O with
  | leaf =>
    intro c hc
    rw [nodes,List.mem_singleton] at hc
    subst c
    exact full_at cert h ctx all
  | introV x c ih =>
    intro d hd
    rw [nodes,List.mem_cons] at hd
    rcases hd with rfl|inside
    · exact full_at cert h ctx all
    · exact ih h.2.2 (NiceTD.ctxValid_introV h ctx) all d inside
  | forgetV x c ih =>
    intro d hd
    rw [nodes,List.mem_cons] at hd
    rcases hd with rfl|inside
    · exact full_at cert h ctx all
    · exact ih h.2 (NiceTD.ctxValid_forgetV ctx) all d inside
  | introE x y c ih =>
    intro d hd
    rw [nodes,List.mem_cons] at hd
    rcases hd with rfl|inside
    · exact full_at cert h ctx all
    refine ih h.2.2.2.2 (NiceTD.ctxValid_introE h ctx) ?_ d inside
    intro e he
    rcases all he with old|out
    · rcases Finset.mem_insert.mp old with eq|here
      · exact .inr (.inl eq)
      · exact .inl here
    · exact .inr (.inr out)
  | join l d left right =>
    intro c hc
    rw [nodes,List.mem_cons,List.mem_append] at hc
    rcases hc with rfl|hl|hr
    · exact full_at cert h ctx all
    · refine left h.2.2.2.1 (NiceTD.ctxValid_join_left h ctx) ?_ c hl
      intro e he
      have mem := all he
      simp only [NiceTD.introEdges,Finset.coe_union,Set.mem_union] at mem ⊢
      tauto
    · refine right h.2.2.2.2 (NiceTD.ctxValid_join_right h ctx) ?_ c hr
      intro e he
      have mem := all he
      simp only [NiceTD.introEdges,Finset.coe_union,Set.mem_union] at mem ⊢
      tauto

/-- The full, uncompressed semantics at all nodes are exact for each
fixed rational assignment. No relation to numbered rows is assumed. -/
theorem full_iff (h : td.RootValid G t) (hm : IsMatching G M) (eq : Agrees M r) :
    (∀ c ∈ nodes td, Full M r c) ↔ IsRankCert G M r := by
  constructor
  · intro good
    have mem : td ∈ nodes td := by cases td <;> simp [nodes]
    obtain ⟨s,run,_,_,safe⟩ := good td mem
    apply (pass_iff hm eq).mp
    unfold Pass
    rw [← h.2.2]
    exact ⟨s,run,safe⟩
  · intro cert
    exact descend cert h.1 (NiceTD.ctxValid_root h) (by rw [h.2.2]; exact Set.subset_union_left)

end URMForestLift.Reduction.Graph
#print axioms URMForestLift.Reduction.Graph.touch
#print axioms URMForestLift.Reduction.Graph.valid_of_safe
#print axioms URMForestLift.Reduction.Graph.valid_of_cert
#print axioms URMForestLift.Reduction.Graph.full_at
#print axioms URMForestLift.Reduction.Graph.descend
#print axioms URMForestLift.Reduction.Graph.full_iff
