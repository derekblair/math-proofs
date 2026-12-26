import URMLevelIntro
import URMLevelJoin
import URMLevelUnary

namespace URMForestLift.Reduction.Cut.Census
open Finset URMSignedRank.Fiber
open Summary.Bits Summary.Bits.Program URMTreewidth
variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {t : ℕ} {td l r : NiceTD V} {M : Finset (Sym2 V)}
    {f : V → Fin (t+1)} {x y : Point (t+1)} {p q : Ranks V} {u v : V}

def startAt (M : Finset (Sym2 V)) (u : V) (i : Fin (t+1)) (x : Point (t+1)) :=
  if u ∈ satVerts M then rise i x else [x]

theorem keep_yes {X : Type} {P : X → Prop} {x : X} (xs : List X) (yes : P x) :
    Blocks.keep P (x::xs) = x :: Blocks.keep P xs := by
  simp [Blocks.keep,yes]

theorem keep_no {X : Type} {P : X → Prop} {x : X} (xs : List X) (no : ¬ P x) :
    Blocks.keep P (x::xs) = Blocks.keep P xs := by
  simp [Blocks.keep,no]

theorem start_eq (z : Bundle (t+1)) (a : Ready M td f z.state.2.2)
    (h : (NiceTD.introV u td).SubtreeValid G t) (fit : InjectiveOnBag (insert u td.bag) f) :
    (z.levels.flatMap fun l => startAt M u (f u) (z,l)).Perm
      (points (Blocks.keep (fun q : Bundle (t+1) =>
        activity q.state (f u) = true ↔ u ∈ satVerts M) (Bundle.add (f u) z))) := by
  have free := a.vacant h fit
  have old : activity z.state (f u) ≠ true := fun bit =>
    Bool.false_ne_true (free.symm.trans bit)
  have act (c : ↥(Introduce.cells z.state.2.2)) :
      activity (Bundle.activate (f u) z c).state (f u) = true := by
    change activity (key (Introduce.activate z.state.2.2 (f u) c)) (f u) = true
    rw [key_active]
    exact (Introduce.isolated _ _ _ a.clean free).1
  let cs := insertCodes z.state.2.2
  let test := fun q : Bundle (t+1) => activity q.state (f u) = true ↔ u ∈ satVerts M
  rw [Bundle.add,if_neg (show z.state.2.2.1 (f u) ≠ true from old)]
  change List.Perm _ (points (Blocks.keep test (z :: cs.map (Bundle.activate (f u) z))))
  by_cases hit : u ∈ satVerts M
  · have yes := Blocks.keep_all test (cs.map (Bundle.activate (f u) z)) (by
      intro y hy
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hy
      exact iff_of_true (act c) hit)
    have no : ¬ test z := fun e => old (e.mpr hit)
    rw [keep_no _ no,yes]
    simp only [startAt,if_pos hit]
    exact rise_eq _ _
  · have off : Blocks.keep test (cs.map (Bundle.activate (f u) z)) = [] := by
      generalize cs = ds
      induction ds with
      | nil => rfl
      | cons c ds ih =>
        have no : ¬ test (Bundle.activate (f u) z c) := fun e => hit (e.mp (act c))
        rw [List.map_cons,keep_no _ no,ih]
    have ok : test z := iff_of_false old hit
    rw [keep_yes _ ok,off]
    have single (ls : Family) : (ls.flatMap fun l => [(z,l)]) = ls.map (Prod.mk z) := by
      induction ls with
      | nil => rfl
      | cons l ls ih => simp [ih]
    simp only [startAt,if_neg hit,single,points,List.flatMap_cons,List.flatMap_nil,List.append_nil] <;>
      exact List.Perm.refl _

theorem start_book (h : (NiceTD.introV u td).SubtreeValid G t)
    (fit : InjectiveOnBag (insert u td.bag) f) (a : Ready M td f x.1.state.2.2)
    (fr : Frame M td f x p) :
    Book (Graph.ground M (.introV u td))
      (fun s => IsRankCert G M s ∧ Same (Graph.ground M td) p s)
      (fun y s => Frame M (.introV u td) f y s ∧ Same (Graph.ground M td) p s)
      (startAt M u (f u) x) := by
  unfold startAt
  split
  · exact intro_book h fit a fr (by assumption)
  · rename_i miss
    obtain ⟨φ,rep,m⟩ := fr
    rw [ground_off M td miss]
    exact Book.one (p := p) ⟨⟨φ,rep.inactive miss,by rw [ground_off M td miss]; exact m⟩,
      Same.refl _ _⟩ (fun _ hs => hs.2)

theorem perm_eq {X : Type} {xs ys : List X} (eq : xs = ys) : xs.Perm ys :=
  by rw [eq] <;> exact List.Perm.refl _

theorem lift_step {A U : Finset V} {need : Ranks V → Prop}
    {ok out : Point (t+1) → Ranks V → Prop} {xs : List (Bundle (t+1))}
    (b : Book A need ok (points xs)) (sub : A ⊆ U)
    (F : Bundle (t+1) → List (Bundle (t+1))) (g : Point (t+1) → List (Point (t+1)))
    (eq : ∀ z ∈ xs, (z.levels.flatMap fun l => g (z,l)).Perm (points (F z)))
    (step : ∀ z : Point (t+1), z.1 ∈ xs → ∀ p, ok z p → Book U (fun s => need s ∧ Same A p s)
      (fun y s => out y s ∧ Same A p s) (g z)) : Book U need out (points (xs.flatMap F)) := by
  refine (b.bind (out := out) (need := need) sub (fun _ h => h) g
    (fun z hz => step z (listed hz))).perm ?_
  unfold points
  simp only [Blocks.regroup,Bundle.after_map]
  exact Blocks.reindex _ _ _ eq

/-- The order labels cover the restrictions of all certificates. They
are separated on each piece even for orders that cannot extend. -/
theorem guided_book (hm : IsMatching G M) (h : td.SubtreeValid G t)
    {O : Set (Sym2 V)} (ctx : td.CtxValid G O)
    (outside : G.edgeSet ⊆ (↑td.introEdges : Set (Sym2 V)) ∪ O)
    (f : V → Fin (t+1)) (fit : InjectiveOnBag td.bag f) (w : Sym2 V → ℤ) :
    Book (Graph.ground M td) (IsRankCert G M) (Frame M td f) (points (guided M w td f)) := by
  induction td generalizing O f with
  | leaf =>
    obtain ⟨p,φ,rep⟩ := realize_leaf M f
    rw [guided]
    change Book _ _ _ [(Bundle.start (t+1),[])]
    refine Book.one (p := p) ⟨φ,rep,?_⟩ ?_
    · simp [mask,asc,Graph.ground,NiceTD.allVerts]
    · simp [Same,Graph.ground,NiceTD.allVerts]
  | introV u c ih =>
    have child : InjectiveOnBag c.bag f := fun i hi j hj =>
      fit i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have cv := NiceTD.ctxValid_introV h ctx
    have ready := fun z (hz : z ∈ guided M w c f) => guided_ready hm h.2.2 cv outside child hz
    rw [guided]
    refine lift_step (ih h.2.2 cv outside f child) (intro_ground M u c) _
      (startAt M u (f u)) (fun z hz => start_eq z (ready z hz) h fit) ?_
    exact fun z hz _ fr => start_book h fit (ready z.1 hz) fr
  | forgetV u c ih =>
    let g := Summary.Bits.Program.restore (c.bag.erase u) f u
    have child : InjectiveOnBag c.bag g := restore_fits _ u f h.1 (NiceTD.bag_card_le h.2) fit
    have cv := NiceTD.ctxValid_forgetV ctx
    have loc (y) (hy : s(u,y) ∈ M) : s(u,y) ∈ c.introEdges :=
      (outside (hm.1 _ hy)).resolve_right (NiceTD.forgetV_no_outside_edge h ctx y)
    rw [guided]
    refine lift_step (ih h.2 cv outside g child) (Finset.Subset.refl _) _ (forgetAt (g u))
      (fun z _ => perm_eq (reduce_eq z (Forget.remaining z.state.2.2 (g u))
        0 0 (Forget.branch z.state.2.2 (g u)))) ?_
    intro z hz p fr
    exact drop_book h child (fun _ hi => if_neg (mem_erase.mp hi).1)
      (guided_ready hm h.2 cv outside child hz) fr (guided_bits hm h.2 cv outside child hz) loc
  | introE u v c ih =>
    have loc : G.edgeSet ⊆ (↑c.introEdges : Set (Sym2 V)) ∪ insert s(u,v) O := by
      intro e he
      rcases outside he with old|out
      · rcases mem_insert.mp old with eq|old
        · exact .inr (.inl eq)
        · exact .inl old
      · exact .inr (.inr out)
    have cv := NiceTD.ctxValid_introE h ctx
    have sub := h.2.2.2.2
    rw [guided]
    refine lift_step (ih sub cv loc f fit) (Finset.Subset.refl _) _
      (edgeAt (f u) (f v) (Graph.flag M s(u,v)) (w s(u,v)))
      (fun z _ => perm_eq (edge_eq _ _ _ _ z)) ?_
    intro z hz p fr
    exact edge_book h fit (guided_ready hm sub cv loc fit hz) fr (guided_bits hm sub cv loc fit hz) _
  | join l r il ir =>
    have other : InjectiveOnBag r.bag f := by rw [← h.1]; exact fit
    have locL : G.edgeSet ⊆ (↑l.introEdges : Set (Sym2 V)) ∪ (O ∪ ↑r.introEdges) := by
      intro i hi
      have hit := outside hi
      simp only [NiceTD.introEdges,coe_union,Set.mem_union] at hit ⊢
      tauto
    have locR : G.edgeSet ⊆ (↑r.introEdges : Set (Sym2 V)) ∪ (O ∪ ↑l.introEdges) := by
      intro i hi
      have hit := outside hi
      simp only [NiceTD.introEdges,coe_union,Set.mem_union] at hit ⊢
      tauto
    have cl := NiceTD.ctxValid_join_left h ctx
    have cr := NiceTD.ctxValid_join_right h ctx
    have hl := h.2.2.2.1
    have hr := h.2.2.2.2
    have a : Graph.ground M l ⊆ Graph.ground M (.join l r) := by
      rw [ground_join]; exact subset_union_left
    have b : Graph.ground M r ⊆ Graph.ground M (.join l r) := by
      rw [ground_join]; exact subset_union_right
    rw [guided]
    refine Book.perm ?_ (cross_blocks _ _)
    refine (il hl cl locL f fit).bind a (fun _ h => h)
      (fun x => (points (guided M w r f)).flatMap (cross x)) ?_
    intro x hx p fr
    refine (ir hr cr locR f other).bind b (fun _ h => h.1) (cross x) ?_
    intro y hy q gr
    exact join_book h fit (guided_ready hm hl cl locL fit (listed hx))
      (guided_ready hm hr cr locR other (listed hy)) (guided_bits hm hl cl locL fit (listed hx))
      (guided_bits hm hr cr locR other (listed hy)) fr gr

end URMForestLift.Reduction.Cut.Census
#print axioms URMForestLift.Reduction.Cut.Census.keep_yes
#print axioms URMForestLift.Reduction.Cut.Census.keep_no
#print axioms URMForestLift.Reduction.Cut.Census.start_eq
#print axioms URMForestLift.Reduction.Cut.Census.start_book
#print axioms URMForestLift.Reduction.Cut.Census.perm_eq
#print axioms URMForestLift.Reduction.Cut.Census.lift_step
#print axioms URMForestLift.Reduction.Cut.Census.guided_book
