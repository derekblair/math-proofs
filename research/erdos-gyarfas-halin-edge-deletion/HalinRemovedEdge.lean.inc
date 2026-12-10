

namespace HalinFringe

def CycleIn (A : V → V → Prop) (n : Nat) : Prop :=
  ∃ x : V, ∃ l : List V,
    3≤n ∧ l.head?=some x ∧ l.length=n ∧ l.Nodup ∧ Trace A (l++[x])

theorem cycleIn_prefix (t : Tree) (A : V → V → Prop) (i : Nat)
    (ha : ∀ x y, Adj t x y → A (i::x) (i::y)) (n : Nat) :
    HasCycle t n → CycleIn A n := by
  rintro ⟨x,l,hn,hh,hl,hd,hw⟩
  refine ⟨i::x,l.map (i::·),hn,prefixed_head i l x hh,by simpa using hl,
    prefix_nodup i l hd,?_⟩
  have hh := trace_map (Adj t) A (i::·) ha _ hw
  simpa only [List.map_append,List.map_cons,List.map_nil] using hh

theorem leaf_boundary : PathAt .leaf (first .leaf) (last .leaf) 0 :=
  ⟨[[]],by decide,by decide,by decide,by decide,by decide⟩

theorem cherry_boundary₁ : PathAt cherry (first cherry) (last cherry) 1 :=
  ⟨[[0],[1]],by decide,by decide,by decide,by decide,by decide⟩

theorem cherry_boundary₂ : PathAt cherry (first cherry) (last cherry) 2 :=
  ⟨[[0],[],[1]],by decide,by decide,by decide,by decide,by decide⟩

theorem dbl_boundary₃ : PathAt doubleCherry (first doubleCherry) (last doubleCherry) 3 :=
  ⟨[[0,0],[0,1],[1,0],[1,1]],by decide,by decide,by decide,by decide,by decide⟩

theorem dbl_boundary₄ : PathAt doubleCherry (first doubleCherry) (last doubleCherry) 4 :=
  ⟨[[0,0],[0],[0,1],[1,0],[1,1]],by decide,by decide,by decide,by decide,by decide⟩

theorem dbl_boundary₅ : PathAt doubleCherry (first doubleCherry) (last doubleCherry) 5 :=
  ⟨[[0,0],[0],[0,1],[1,0],[1],[1,1]],by decide,by decide,by decide,by decide,by decide⟩

theorem dbl_boundary₆ : PathAt doubleCherry (first doubleCherry) (last doubleCherry) 6 :=
  ⟨[[0,0],[0,1],[0],[],[1],[1,0],[1,1]],by decide,by decide,by decide,by decide,by decide⟩

theorem dbl_l₆ : PathAt doubleCherry [] (first doubleCherry) 6 :=
  ⟨[[],[1],[1,1],[1,0],[0,1],[0],[0,0]],by decide,by decide,by decide,by decide,by decide⟩

theorem dbl_r₆ : PathAt doubleCherry [] (last doubleCherry) 6 :=
  ⟨[[],[0],[0,0],[0,1],[1,0],[1],[1,1]],by decide,by decide,by decide,by decide,by decide⟩

def endLeaf (lastEnd : Bool) (t : Tree) : V :=
  if lastEnd then last t else first t

/-- Literal removed-exterior-edge model: retain a distinguished leaf
at [], its tree edge and one of its two outer-cycle incidences. -/
def slitEdges (t : Tree) (lastEnd : Bool) : List (V × V) :=
  [([], [0]),([], 0::endLeaf lastEnd t)] ++
    (fringeEdges t).map (fun (x,y) => (0::x,0::y))

def slitAdj (t : Tree) (lastEnd : Bool) (x y : V) : Prop :=
  (x,y)∈slitEdges t lastEnd ∨ (y,x)∈slitEdges t lastEnd

theorem slit_child (t : Tree) (b : Bool) (x y : V) :
    Adj t x y → slitAdj t b (0::x) (0::y) := by
  intro h
  rcases h with h|h
  · exact Or.inl (List.mem_append_right _ (List.mem_map.mpr ⟨(x,y),h,rfl⟩))
  · exact Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨(y,x),h,rfl⟩))

theorem slit_edge (t : Tree) (b : Bool) : slitAdj t b [] [0] :=
  Or.inl (List.mem_append_left _ List.mem_cons_self)

theorem slit_end (t : Tree) (b : Bool) : slitAdj t b [] (0::endLeaf b t) :=
  Or.inl (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem slit_cycle_of_path (t : Tree) (b : Bool) (n : Nat) (hn : 1≤n)
    (h : PathAt t [] (endLeaf b t) n) :
    CycleIn (slitAdj t b) (n+2) := by
  obtain ⟨l,hh,hl,hz,hd,ht⟩ := h
  let ls := l.map (0::·)
  have hhead : ls.head?=some [0] := prefixed_head _ _ _ hh
  have hlast : ls.getLast?=some (0::endLeaf b t) := prefixed_last _ _ _ hl
  have hh' : Trace (slitAdj t b) ([]::ls) :=
    trace_append_bridge _ [[]] ls rfl hhead True.intro
      (trace_map _ _ _ (slit_child t b) l ht) (slit_edge t b)
  refine ⟨[],[]::ls,by omega,rfl,?_,?_,?_⟩
  · simp only [ls,List.length_cons,List.length_map,hz]
  · refine List.nodup_cons.mpr ⟨?_,prefix_nodup 0 l hd⟩
    intro hh
    obtain ⟨w,_,he⟩ := List.mem_map.mp hh
    cases he
  · apply trace_append_bridge _ _ [[]] (a := 0::endLeaf b t) (b := [])
    · simp [List.getLast?_cons,hlast]
    · rfl
    · exact hh'
    · trivial
    · exact Or.symm (slit_end t b)

/-- A nontrivial rooted fringe with a pendant root leaf and only one
retained outer incidence always has C4 or C8. -/
theorem exterior_slit_short_cycle (t : Tree) (hne : t≠.leaf) (lastEnd : Bool) :
    CycleIn (slitAdj t lastEnd) 4 ∨ CycleIn (slitAdj t lastEnd) 8 := by
  classical
  by_cases h₄ : HasCycle t 4
  · exact Or.inl (cycleIn_prefix t _ 0 (slit_child t lastEnd) 4 h₄)
  · by_cases h₈ : HasCycle t 8
    · exact Or.inr (cycleIn_prefix t _ 0 (slit_child t lastEnd) 8 h₈)
    · obtain ⟨a,rfl⟩ := openFringe_classify t h₄ h₈
      have hpath : PathAt (shape a) [] (endLeaf lastEnd (shape a)) 2 := by
        cases a
        · exact False.elim (hne rfl)
        · cases lastEnd
          · exact cherry_l₂
          · exact cherry_r₂
        · cases lastEnd
          · exact dbl_l₂
          · exact dbl_r₂
      exact Or.inl (slit_cycle_of_path (shape a) lastEnd 2 (by decide) hpath)

/-- Literal removed-tree-edge model: two component fringes whose
consecutive leaf intervals meet at exactly two outer-cycle seams.
The edge between their roots has already been deleted. -/
def splitEdges (t u : Tree) : List (V × V) :=
  [(0::last t,1::first u),(1::last u,0::first t)] ++
    ((fringeEdges t).map (fun (x,y) => (0::x,0::y)) ++
     (fringeEdges u).map (fun (x,y) => (1::x,1::y)))

def splitAdj (t u : Tree) (x y : V) : Prop :=
  (x,y)∈splitEdges t u ∨ (y,x)∈splitEdges t u

theorem split_left (t u : Tree) (x y : V) :
    Adj t x y → splitAdj t u (0::x) (0::y) := by
  intro h
  rcases h with h|h
  · exact Or.inl (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map.mpr ⟨(x,y),h,rfl⟩)))
  · exact Or.inr (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map.mpr ⟨(y,x),h,rfl⟩)))

theorem split_right (t u : Tree) (x y : V) :
    Adj u x y → splitAdj t u (1::x) (1::y) := by
  intro h
  rcases h with h|h
  · exact Or.inl (List.mem_append_right _
      (List.mem_append_right _ (List.mem_map.mpr ⟨(x,y),h,rfl⟩)))
  · exact Or.inr (List.mem_append_right _
      (List.mem_append_right _ (List.mem_map.mpr ⟨(y,x),h,rfl⟩)))

theorem split_seam₁ (t u : Tree) : splitAdj t u (0::last t) (1::first u) :=
  Or.inl (List.mem_append_left _ List.mem_cons_self)

theorem split_seam₂ (t u : Tree) : splitAdj t u (1::last u) (0::first t) :=
  Or.inl (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- Across the two actual seams, two simple boundary paths make one
simple cycle. One side may be a zero-edge singleton. -/
theorem split_cycle_of_paths (t u : Tree) (m n : Nat) (hmin : 1≤m+n)
    (h₀ : PathAt t (first t) (last t) m) (h₁ : PathAt u (first u) (last u) n) :
    CycleIn (splitAdj t u) (m+n+2) := by
  obtain ⟨l,lh,ll,lz,ld,lt⟩ := h₀
  obtain ⟨r,rh,rl,rz,rd,rt⟩ := h₁
  let a := l.map (0::·)
  let b := r.map (1::·)
  have ah : a.head?=some (0::first t) := prefixed_head _ _ _ lh
  have al : a.getLast?=some (0::last t) := prefixed_last _ _ _ ll
  have bh : b.head?=some (1::first u) := prefixed_head _ _ _ rh
  have bl : b.getLast?=some (1::last u) := prefixed_last _ _ _ rl
  have ht : Trace (splitAdj t u) (a++b) := trace_append_bridge _ _ _ al bh
    (trace_map _ _ _ (split_left t u) l lt) (trace_map _ _ _ (split_right t u) r rt)
    (split_seam₁ t u)
  refine ⟨0::first t,a++b,by omega,?_,?_,?_,?_⟩
  · simp [List.head?_append,ah]
  · simp only [List.length_append,a,b,List.length_map,lz,rz]
    omega
  · refine List.nodup_append.mpr ⟨prefix_nodup _ _ ld,prefix_nodup _ _ rd,?_⟩
    intro x hx y hy he
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hy
    exact (by decide : 0≠1) (List.cons.inj he).1
  · apply trace_append_bridge _ _ [0::first t] (a := 1::last u) (b := 0::first t)
    · simp [List.getLast?_append,bl]
    · rfl
    · exact ht
    · trivial
    · exact split_seam₂ t u

theorem tree_split_short_cycle (t u : Tree) (hne : t≠.leaf ∨ u≠.leaf) :
    CycleIn (splitAdj t u) 4 ∨ CycleIn (splitAdj t u) 8 := by
  classical
  by_cases l4 : HasCycle t 4
  · exact Or.inl (cycleIn_prefix t _ 0 (split_left t u) 4 l4)
  by_cases l8 : HasCycle t 8
  · exact Or.inr (cycleIn_prefix t _ 0 (split_left t u) 8 l8)
  by_cases r4 : HasCycle u 4
  · exact Or.inl (cycleIn_prefix u _ 1 (split_right t u) 4 r4)
  by_cases r8 : HasCycle u 8
  · exact Or.inr (cycleIn_prefix u _ 1 (split_right t u) 8 r8)
  obtain ⟨a,rfl⟩ := openFringe_classify t l4 l8
  obtain ⟨b,rfl⟩ := openFringe_classify u r4 r8
  cases a <;> cases b
  · exact False.elim (hne.elim (fun h => h rfl) (fun h => h rfl))
  · exact Or.inl (split_cycle_of_paths _ _ 0 2 (by decide) leaf_boundary cherry_boundary₂)
  · exact Or.inr (split_cycle_of_paths _ _ 0 6 (by decide) leaf_boundary dbl_boundary₆)
  · exact Or.inl (split_cycle_of_paths _ _ 2 0 (by decide) cherry_boundary₂ leaf_boundary)
  · exact Or.inl (split_cycle_of_paths _ _ 1 1 (by decide) cherry_boundary₁ cherry_boundary₁)
  · exact Or.inr (split_cycle_of_paths _ _ 1 5 (by decide) cherry_boundary₁ dbl_boundary₅)
  · exact Or.inr (split_cycle_of_paths _ _ 6 0 (by decide) dbl_boundary₆ leaf_boundary)
  · exact Or.inr (split_cycle_of_paths _ _ 5 1 (by decide) dbl_boundary₅ cherry_boundary₁)
  · exact Or.inr (split_cycle_of_paths _ _ 3 3 (by decide) dbl_boundary₃ dbl_boundary₃)

/-- Edge-rooted recursive deletion representation. The exterior case is
rooted at a slit leaf; the tree case is rooted at both ends of a cut edge.
The planar theorem transports a deleted Halin graph to one of these models. -/
inductive RemovedEdgeModel where
  | exterior (t : Tree) (nonleaf : t≠.leaf) (lastEnd : Bool)
  | tree (t u : Tree) (nontrivial : t≠.leaf ∨ u≠.leaf)

def RemovedEdgeModel.adj : RemovedEdgeModel → V → V → Prop
  | .exterior t _ b => slitAdj t b
  | .tree t u _ => splitAdj t u

theorem removed_edge_model_short_cycle (G : RemovedEdgeModel) :
    CycleIn G.adj 4 ∨ CycleIn G.adj 8 := by
  cases G with
  | exterior t ht b => exact exterior_slit_short_cycle t ht b
  | tree t u ht => exact tree_split_short_cycle t u ht

def Active {W : Type} (A : W → W → Prop) (x : W) : Prop := ∃ y, A x y

theorem active_prefix {W : Type} (A : W → W → Prop) (l : List W)
    (z : W) (h : Trace A (l++[z])) :
    ∀ x, x∈l → Active A x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil =>
      intro x hx
      obtain rfl : x=a := by simpa using hx
      exact ⟨z,h.1⟩
    | cons b l =>
      intro x hx
      exact (List.mem_cons.mp hx).elim
        (fun e => e.symm ▸ (show Active A a from ⟨b,h.1⟩)) (ih h.2 x)

theorem nodup_map_on {W U : Type} (f : W → U) (l : List W)
    (hn : l.Nodup) (hinj : ∀ x y, x∈l → y∈l → f x=f y → x=y) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    have hd := List.nodup_cons.mp hn
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
      have eq := hinj y a (List.mem_cons_of_mem _ hy) List.mem_cons_self he
      exact hd.1 (eq ▸ hy)
    · exact ih hd.2 (fun x y hx hy h =>
        hinj x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy) h)

def GraphCycle {W : Type} (A : W → W → Prop) (n : Nat) : Prop :=
  ∃ x : W, ∃ l : List W,
    3≤n ∧ l.head?=some x ∧ l.length=n ∧ l.Nodup ∧ Trace A (l++[x])

/-- The label map need only be injective on actual participating
vertices, not on the infinite address type of the fringe model. -/
theorem cycleIn_transport {W : Type} (A : V → V → Prop) (B : W → W → Prop)
    (f : V → W) (hadj : ∀ x y, A x y → B (f x) (f y))
    (hinj : ∀ x y, Active A x → Active A y → f x=f y → x=y)
    (n : Nat) (h : CycleIn A n) : GraphCycle B n := by
  obtain ⟨x,l,hn,hh,hlen,hd,hw⟩ := h
  have ha := active_prefix A l x hw
  refine ⟨f x,l.map f,hn,?_,by simpa using hlen,
    nodup_map_on f l hd (fun a b h₁ h₂ => hinj a b (ha a h₁) (ha b h₂)),?_⟩
  · simp [List.head?_map,hh]
  · have h := trace_map A B f hadj _ hw
    simpa only [List.map_append,List.map_cons,List.map_nil] using h

theorem removed_edge_model_embeds_short_cycle {W : Type}
    (G : RemovedEdgeModel) (B : W → W → Prop) (f : V → W)
    (hadj : ∀ x y, G.adj x y → B (f x) (f y))
    (hinj : ∀ x y, Active G.adj x → Active G.adj y → f x=f y → x=y) :
    GraphCycle B 4 ∨ GraphCycle B 8 := by
  exact Or.elim (removed_edge_model_short_cycle G)
    (fun h => Or.inl (cycleIn_transport G.adj B f hadj hinj 4 h))
    (fun h => Or.inr (cycleIn_transport G.adj B f hadj hinj 8 h))

#print axioms removed_edge_model_embeds_short_cycle
#print axioms split_cycle_of_paths
#print axioms exterior_slit_short_cycle
#print axioms tree_split_short_cycle
#print axioms removed_edge_model_short_cycle
end HalinFringe
