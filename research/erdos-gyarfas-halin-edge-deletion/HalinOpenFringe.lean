import Lean

namespace HalinFringe

inductive Tree where
  | leaf
  | fork (k : Nat) (hk : 2≤k) (child : Fin k → Tree)

abbrev V := List Nat

def first : Tree → V
  | .leaf => []
  | .fork _ hk child => 0 :: first (child ⟨0,by omega⟩)
termination_by structural t => t

def last : Tree → V
  | .leaf => []
  | .fork k hk child => (k-1) :: last (child ⟨k-1,by omega⟩)
termination_by structural t => t

def fringeEdges : Tree → List (V × V)
  | .leaf => []
  | .fork k _ child =>
    (List.ofFn fun i : Fin k => (([] : V),[i.val])) ++
    ((List.ofFn fun i : Fin k => ((fringeEdges (child i)).map
      fun (a,b) => (i.val::a,i.val::b))).flatten) ++
    (List.ofFn fun i : Fin (k-1) =>
      (i.val::last (child ⟨i.val,by omega⟩),(i.val+1)::first (child ⟨i.val+1,by omega⟩)))
termination_by structural t => t

def Adj (t : Tree) (x y : V) : Prop :=
  (x,y)∈fringeEdges t ∨ (y,x)∈fringeEdges t

instance (t : Tree) (x y : V) : Decidable (Adj t x y) := by unfold Adj; infer_instance

theorem adj_symm (t : Tree) (x y : V) : Adj t x y → Adj t y x := Or.symm

def Trace {T : Type} (A : T → T → Prop) : List T → Prop
  | [] => True
  | [_] => True
  | x::y::l => A x y ∧ Trace A (y::l)

def decidableTrace {T : Type} (A : T → T → Prop) [∀ x y, Decidable (A x y)] :
    ∀ l, Decidable (Trace A l)
  | [] => isTrue True.intro
  | [_] => isTrue True.intro
  | x::y::l => by
    change Decidable (A x y ∧ Trace A (y::l))
    letI := decidableTrace A (y::l)
    infer_instance

instance {T : Type} (A : T → T → Prop) [∀ x y, Decidable (A x y)] (l : List T) :
    Decidable (Trace A l) := decidableTrace A l

theorem trace_map {T U : Type} (A : T → T → Prop) (B : U → U → Prop)
    (f : T → U) (hf : ∀ a b, A a b → B (f a) (f b)) (l : List T)
    (h : Trace A l) : Trace B (l.map f) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    cases l with
    | nil => trivial
    | cons b l => exact ⟨hf _ _ h.1,ih h.2⟩

theorem trace_append_bridge {T : Type} (A : T → T → Prop)
    (l r : List T) {a b : T}
    (hl : l.getLast? = some a) (hr : r.head? = some b)
    (hleft : Trace A l) (hright : Trace A r) (he : A a b) :
    Trace A (l++r) := by
  induction l with
  | nil => simp at hl
  | cons x l ih =>
    cases l with
    | nil =>
      have hxa : x=a := by simpa using hl
      subst a
      cases r with
      | nil => simp at hr
      | cons y r =>
        have hyb : y=b := by simpa using hr
        subst b
        exact ⟨he,hright⟩
    | cons y l =>
      have hh : (y::l).getLast?=some a := by
        simpa only [List.getLast?_cons,Option.getD_some,Option.some.injEq] using hl
      exact ⟨hleft.1,ih hh hleft.2⟩

theorem trace_reverse {T : Type} (A : T → T → Prop)
    (hs : ∀ x y, A x y → A y x) (l : List T) (h : Trace A l) :
    Trace A l.reverse := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    cases l with
    | nil => trivial
    | cons b l =>
      rw [List.reverse_cons]
      exact trace_append_bridge A (b::l).reverse [a] (by simp) rfl
        (ih h.2) True.intro (hs _ _ h.1)

def PathAt (t : Tree) (x y : V) (n : Nat) : Prop :=
  ∃ l : List V, l.head?=some x ∧ l.getLast?=some y ∧
    l.length=n+1 ∧ l.Nodup ∧ Trace (Adj t) l

def HasCycle (t : Tree) (n : Nat) : Prop :=
  ∃ x : V, ∃ l : List V,
    3≤n ∧ l.head?=some x ∧ l.length=n ∧ l.Nodup ∧ Trace (Adj t) (l++[x])

theorem path_reverse (t : Tree) (x y : V) (n : Nat) :
    PathAt t x y n → PathAt t y x n := by
  rintro ⟨l,hh,hl,hlen,hn,ht⟩
  exact ⟨l.reverse,by simpa using hl,by simpa using hh,by simpa using hlen,
    (List.reverse_perm (l := l)).symm.nodup hn,trace_reverse (Adj t) (adj_symm t) l ht⟩

theorem root_adj (k : Nat) (hk : 2≤k) (child : Fin k → Tree) (i : Fin k) :
    Adj (.fork k hk child) [] [i.val] := by
  apply Or.inl
  simp only [fringeEdges,List.mem_append]
  exact Or.inl (Or.inl (List.mem_ofFn.mpr ⟨i,rfl⟩))

theorem child_adj (k : Nat) (hk : 2≤k) (child : Fin k → Tree) (i : Fin k) (a b : V) :
    Adj (child i) a b → Adj (.fork k hk child) (i.val::a) (i.val::b) := by
  have go (u v : V) (h : (u,v)∈fringeEdges (child i)) :
      (i.val::u,i.val::v)∈fringeEdges (.fork k hk child) := by
    simp only [fringeEdges,List.mem_append]
    apply Or.inl ∘ Or.inr
    apply List.mem_flatten.mpr
    refine ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
    exact List.mem_map.mpr ⟨(u,v),h,rfl⟩
  intro h
  exact h.elim (fun h => Or.inl (go a b h)) (fun h => Or.inr (go b a h))

theorem seam_adj (k : Nat) (hk : 2≤k) (child : Fin k → Tree)
    (j : Nat) (hj : j+1<k) :
    Adj (.fork k hk child) (j::last (child ⟨j,by omega⟩))
      ((j+1)::first (child ⟨j+1,hj⟩)) := by
  apply Or.inl
  simp only [fringeEdges,List.mem_append]
  exact Or.inr (List.mem_ofFn.mpr ⟨⟨j,by omega⟩,rfl⟩)

theorem prefix_nodup (i : Nat) (l : List V) (h : l.Nodup) :
    (l.map (i::·)).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map]
  exact h.imp (fun hneq he => hneq (List.cons.inj he).2)

theorem lift_child_cycle (k : Nat) (hk : 2≤k) (child : Fin k → Tree) (i : Fin k)
    (n : Nat) : HasCycle (child i) n → HasCycle (.fork k hk child) n := by
  rintro ⟨x,l,hn,hh,hl,hd,hw⟩
  refine ⟨i.val::x,l.map (i.val::·),hn,?_,by simpa using hl,prefix_nodup i.val l hd,?_⟩
  · simpa [List.head?_map,hh]
  · have hh := trace_map (Adj (child i)) (Adj (.fork k hk child)) (i.val::·)
      (child_adj k hk child i) _ hw
    simpa [List.map_append] using hh

theorem prefixed_head (i : Nat) (l : List V) (x : V) (h : l.head?=some x) :
    (l.map (i::·)).head?=some (i::x) := by simp [List.head?_map,h]

theorem prefixed_last (i : Nat) (l : List V) (x : V) (h : l.getLast?=some x) :
    (l.map (i::·)).getLast?=some (i::x) := by simp [List.getLast?_map,h]

/-- Genuine boundary paths in adjacent child graphs compose with their
seam and two root edges to a simple cycle, including zero-length leaves. -/
theorem adjacent_child_cycle (k : Nat) (hk : 2≤k) (child : Fin k → Tree)
    (j : Nat) (hj : j+1<k) (p q : Nat)
    (hp : PathAt (child ⟨j,by omega⟩) [] (last (child ⟨j,by omega⟩)) p)
    (hq : PathAt (child ⟨j+1,hj⟩) [] (first (child ⟨j+1,hj⟩)) q) :
    HasCycle (.fork k hk child) (p+q+3) := by
  let t := Tree.fork k hk child
  have hqr := path_reverse (child ⟨j+1,hj⟩) _ _ q hq
  obtain ⟨l,lh,ll,lz,ld,lt⟩ := hp
  obtain ⟨r,rh,rl,rz,rd,rt⟩ := hqr
  let a := l.map (j::·)
  let b := r.map ((j+1)::·)
  have ah : a.head?=some [j] := prefixed_head _ _ _ lh
  have al : a.getLast?=some (j::last (child ⟨j,by omega⟩)) := prefixed_last _ _ _ ll
  have bh : b.head?=some ((j+1)::first (child ⟨j+1,hj⟩)) := prefixed_head _ _ _ rh
  have bl : b.getLast?=some [j+1] := prefixed_last _ _ _ rl
  have at' : Trace (Adj t) a := trace_map _ _ _ (child_adj k hk child ⟨j,by omega⟩) l lt
  have bt : Trace (Adj t) b := trace_map _ _ _ (child_adj k hk child ⟨j+1,hj⟩) r rt
  have htr : Trace (Adj t) (a++b) := trace_append_bridge _ _ _ al bh at' bt
    (seam_adj k hk child j hj)
  have hf : Trace (Adj t) ([]::(a++b)) := trace_append_bridge _ [[]] _
    (by rfl) (by simp [List.head?_append,ah]) True.intro htr
    (root_adj k hk child ⟨j,by omega⟩)
  have hlast' : ([]::(a++b)).getLast?=some [j+1] := by
    simp [List.getLast?_cons,List.getLast?_append,bl]
  refine ⟨[],[]::(a++b),by omega,rfl,?_,?_,?_⟩
  · simp only [a,b,List.length_cons,List.length_append,List.length_map,lz,rz]
    omega
  · apply List.nodup_cons.mpr
    constructor
    · intro hm
      rcases List.mem_append.mp hm with hm|hm
      · obtain ⟨z,_,he⟩ := List.mem_map.mp hm
        cases he
      · obtain ⟨z,_,he⟩ := List.mem_map.mp hm
        cases he
    · refine List.nodup_append.mpr ⟨prefix_nodup _ _ ld,prefix_nodup _ _ rd,?_⟩
      intro x hx y hy he
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      have hj' := (List.cons.inj he).1
      omega
  · exact trace_append_bridge _ _ [[]] hlast' rfl hf True.intro
      (adj_symm t _ _ (root_adj k hk child ⟨j+1,hj⟩))

def bin (a b : Tree) : Tree :=
  .fork 2 (by decide) (fun i => if i.val=0 then a else b)

abbrev cherry := bin .leaf .leaf
abbrev doubleCherry := bin cherry cherry

inductive Tag where
  | A | B | C
  deriving DecidableEq

def shape : Tag → Tree
  | .A => .leaf
  | .B => cherry
  | .C => doubleCherry

theorem leaf_l : PathAt .leaf [] (first .leaf) 0 :=
  ⟨[[]],by decide,by decide,by decide,by decide,by decide⟩
theorem leaf_r : PathAt .leaf [] (last .leaf) 0 :=
  ⟨[[]],by decide,by decide,by decide,by decide,by decide⟩
theorem cherry_l₁ : PathAt cherry [] (first cherry) 1 :=
  ⟨[[],[0]],by decide,by decide,by decide,by decide,by decide⟩
theorem cherry_r₁ : PathAt cherry [] (last cherry) 1 :=
  ⟨[[],[1]],by decide,by decide,by decide,by decide,by decide⟩
theorem cherry_l₂ : PathAt cherry [] (first cherry) 2 :=
  ⟨[[],[1],[0]],by decide,by decide,by decide,by decide,by decide⟩
theorem cherry_r₂ : PathAt cherry [] (last cherry) 2 :=
  ⟨[[],[0],[1]],by decide,by decide,by decide,by decide,by decide⟩
theorem dbl_l₂ : PathAt doubleCherry [] (first doubleCherry) 2 :=
  ⟨[[],[0],[0,0]],by decide,by decide,by decide,by decide,by decide⟩
theorem dbl_r₂ : PathAt doubleCherry [] (last doubleCherry) 2 :=
  ⟨[[],[1],[1,1]],by decide,by decide,by decide,by decide,by decide⟩
theorem dbl_l₃ : PathAt doubleCherry [] (first doubleCherry) 3 :=
  ⟨[[],[0],[0,1],[0,0]],by decide,by decide,by decide,by decide,by decide⟩
theorem dbl_r₃ : PathAt doubleCherry [] (last doubleCherry) 3 :=
  ⟨[[],[1],[1,0],[1,1]],by decide,by decide,by decide,by decide,by decide⟩
theorem dbl_l₄ : PathAt doubleCherry [] (first doubleCherry) 4 :=
  ⟨[[],[1],[1,0],[0,1],[0,0]],by decide,by decide,by decide,by decide,by decide⟩
theorem dbl_r₄ : PathAt doubleCherry [] (last doubleCherry) 4 :=
  ⟨[[],[0],[0,1],[1,0],[1,1]],by decide,by decide,by decide,by decide,by decide⟩
theorem dbl_l₅ : PathAt doubleCherry [] (first doubleCherry) 5 :=
  ⟨[[],[1],[1,1],[1,0],[0,1],[0,0]],by decide,by decide,by decide,by decide,by decide⟩
theorem dbl_r₅ : PathAt doubleCherry [] (last doubleCherry) 5 :=
  ⟨[[],[0],[0,0],[0,1],[1,0],[1,1]],by decide,by decide,by decide,by decide,by decide⟩

theorem adjacent_tags (k : Nat) (hk : 2≤k) (child : Fin k → Tree)
    (j : Nat) (hj : j+1<k) (a b : Tag)
    (ha : child ⟨j,by omega⟩ = shape a) (hb : child ⟨j+1,hj⟩ = shape b)
    (h₄ : ¬ HasCycle (.fork k hk child) 4) (h₈ : ¬ HasCycle (.fork k hk child) 8) :
    (a=.A ∧ b=.A) ∨ (a=.B ∧ b=.B) := by
  have bad (m n : Nat) (ha' : PathAt (shape a) [] (last (shape a)) m)
      (hb' : PathAt (shape b) [] (first (shape b)) n) :
      HasCycle (.fork k hk child) (m+n+3) := adjacent_child_cycle k hk child j hj m n
        (by rwa [ha]) (by rwa [hb])
  cases a <;> cases b
  · exact Or.inl ⟨rfl,rfl⟩
  · exact False.elim (h₄ (bad 0 1 leaf_r cherry_l₁))
  · exact False.elim (h₈ (bad 0 5 leaf_r dbl_l₅))
  · exact False.elim (h₄ (bad 1 0 cherry_r₁ leaf_l))
  · exact Or.inr ⟨rfl,rfl⟩
  · exact False.elim (h₈ (bad 1 4 cherry_r₁ dbl_l₄))
  · exact False.elim (h₈ (bad 5 0 dbl_r₅ leaf_l))
  · exact False.elim (h₈ (bad 4 1 dbl_r₄ cherry_l₁))
  · exact False.elim (h₈ (bad 2 3 dbl_r₂ dbl_l₃))

theorem three_leaves_cycle (k : Nat) (hk : 2≤k) (h₃ : 3≤k) (child : Fin k → Tree)
    (h0 : child ⟨0,by omega⟩ = .leaf)
    (h1 : child ⟨1,by omega⟩ = .leaf)
    (h2 : child ⟨2,by omega⟩ = .leaf) :
    HasCycle (.fork k hk child) 4 := by
  have e01 : Adj (.fork k hk child) [0] [1] := by
    simpa only [h0,h1,first,last] using seam_adj k hk child 0 (by omega)
  have e12 : Adj (.fork k hk child) [1] [2] := by
    simpa only [h1,h2,first,last] using seam_adj k hk child 1 (by omega)
  refine ⟨[],[[],[0],[1],[2]],by decide,rfl,rfl,by decide,?_⟩
  exact ⟨root_adj k hk child ⟨0,by omega⟩,
    e01,e12,adj_symm _ _ _ (root_adj k hk child ⟨2,by omega⟩),True.intro⟩

theorem three_cherries_cycle (k : Nat) (hk : 2≤k) (h₃ : 3≤k) (child : Fin k → Tree)
    (h0 : child ⟨0,by omega⟩ = cherry)
    (h1 : child ⟨1,by omega⟩ = cherry)
    (h2 : child ⟨2,by omega⟩ = cherry) :
    HasCycle (.fork k hk child) 8 := by
  have hfirst : first cherry=[0] := by decide
  have hlast : last cherry=[1] := by decide
  have e01 : Adj (.fork k hk child) [0,1] [1,0] := by
    simpa only [h0,h1,hfirst,hlast] using seam_adj k hk child 0 (by omega)
  have e12 : Adj (.fork k hk child) [1,1] [2,0] := by
    simpa only [h1,h2,hfirst,hlast] using seam_adj k hk child 1 (by omega)
  have a : Adj (.fork k hk child) [0] [0,1] :=
    child_adj k hk child ⟨0,by omega⟩ [] [1] (by rw [h0]; decide)
  have b : Adj (.fork k hk child) [1,0] [1,1] :=
    child_adj k hk child ⟨1,by omega⟩ [0] [1] (by rw [h1]; decide)
  have c : Adj (.fork k hk child) [2,0] [2,1] :=
    child_adj k hk child ⟨2,by omega⟩ [0] [1] (by rw [h2]; decide)
  have d : Adj (.fork k hk child) [2,1] [2] :=
    child_adj k hk child ⟨2,by omega⟩ [1] [] (by rw [h2]; decide)
  refine ⟨[],[[],[0],[0,1],[1,0],[1,1],[2,0],[2,1],[2]],by decide,rfl,rfl,by decide,?_⟩
  exact ⟨root_adj k hk child ⟨0,by omega⟩,a,e01,b,e12,c,d,
    adj_symm _ _ _ (root_adj k hk child ⟨2,by omega⟩),True.intro⟩

theorem bin_fork_eq (hk : 2≤2) (child : Fin 2 → Tree) (a : Tree)
    (h0 : child ⟨0,by decide⟩=a) (h1 : child ⟨1,by decide⟩=a) :
    Tree.fork 2 hk child = bin a a := by
  unfold bin
  congr
  funext i
  have hi : i.val=0 ∨ i.val=1 := by
    have := i.isLt
    omega
  rcases hi with h|h
  · have ei : i=(⟨0,by decide⟩ : Fin 2) := Fin.ext h
    subst i
    simpa using h0
  · have ei : i=(⟨1,by decide⟩ : Fin 2) := Fin.ext h
    subst i
    simpa using h1

/-- Actual recursively constructed open-fringe graph classification in
the direction required for obstruction: no C4/C8 implies one of the
three exact shapes. Arbitrary arity ≥2, not just binary. -/
theorem openFringe_classify (t : Tree) (h₄ : ¬ HasCycle t 4) (h₈ : ¬ HasCycle t 8) :
    ∃ a : Tag, t=shape a := by
  classical
  induction t with
  | leaf => exact ⟨.A,rfl⟩
  | fork k hk child ih =>
    have hchild (i : Fin k) : ∃ a, child i=shape a :=
      ih i (fun h => h₄ (lift_child_cycle k hk child i 4 h))
           (fun h => h₈ (lift_child_cycle k hk child i 8 h))
    let tags (i : Fin k) : Tag := Classical.choose (hchild i)
    have hshape (i : Fin k) : child i=shape (tags i) := Classical.choose_spec (hchild i)
    have hpair (j : Nat) (hj : j+1<k) :
        (tags ⟨j,by omega⟩=.A ∧ tags ⟨j+1,hj⟩=.A) ∨
        (tags ⟨j,by omega⟩=.B ∧ tags ⟨j+1,hj⟩=.B) :=
      adjacent_tags k hk child j hj _ _ (hshape _) (hshape _) h₄ h₈
    have uniform (j : Nat) (hj : j<k) : tags ⟨j,hj⟩=tags ⟨0,by omega⟩ := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have he : tags ⟨j+1,hj⟩=tags ⟨j,by omega⟩ := by
          rcases hpair j hj with h|h <;> exact h.2.trans h.1.symm
        exact he.trans (ih (by omega))
    rcases hpair 0 (by omega) with hA|hB
    · have allA (i : Fin k) : child i=.leaf := by
        rw [hshape i,uniform i.val i.isLt,hA.1]
        rfl
      by_cases ht : k=2
      · subst k
        exact ⟨.B,bin_fork_eq hk child .leaf (allA _) (allA _)⟩
      · exact False.elim (h₄ (three_leaves_cycle k hk (by omega) child (allA _) (allA _) (allA _)))
    · have allB (i : Fin k) : child i=cherry := by
        rw [hshape i,uniform i.val i.isLt,hB.1]
        rfl
      by_cases ht : k=2
      · subst k
        exact ⟨.C,bin_fork_eq hk child cherry (allB _) (allB _)⟩
      · exact False.elim (h₈ (three_cherries_cycle k hk (by omega) child (allB _) (allB _) (allB _)))

#print axioms adjacent_child_cycle
#print axioms openFringe_classify
end HalinFringe
