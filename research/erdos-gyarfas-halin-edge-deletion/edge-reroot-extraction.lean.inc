

namespace HalinFringe
namespace PlaneBridge
variable {X : Type}

def links : List X → List (X × X)
  | [] => []
  | [_] => []
  | a::b::l => (a,b)::links (b::l)

def seam (l r : List X) : List (X × X) :=
  match l.getLast?,r.head? with
  | some a,some b => [(a,b)]
  | _,_ => []

def ring (l : List X) : List (X × X) := links l ++ seam l l

theorem links_append_bridge (l r : List X) :
    links (l++r)=links l++seam l r++links r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil =>
      cases r with
      | nil => rfl
      | cons b r => rfl
    | cons b l =>
      have he : seam (a::b::l) r = seam (b::l) r := by
        simp [seam,List.getLast?_cons]
      simp only [List.cons_append,links,he]
      exact congrArg ((a,b)::·) ih

theorem head_append_nonempty (l r : List X) (h : l≠[]) :
    (l++r).head?=l.head? := by
  cases l with
  | nil => contradiction
  | cons a l => rfl

theorem last_append_nonempty (l r : List X) (h : r≠[]) :
    (l++r).getLast?=r.getLast? := by
  cases r with
  | nil => contradiction
  | cons a r => simp [List.getLast?_append,List.getLast?_cons]

theorem ring_rotate (l r : List X) :
    (ring (l++r)).Perm (ring (r++l)) := by
  by_cases hl : l=[]
  · subst l
    simp
  by_cases hr : r=[]
  · subst r
    simp
  have h₁ : seam (l++r) (l++r) = seam r l := by
    simp only [seam,head_append_nonempty _ _ hl,last_append_nonempty _ _ hr]
  have h₂ : seam (r++l) (r++l) = seam l r := by
    simp only [seam,head_append_nonempty _ _ hr,last_append_nonempty _ _ hl]
  unfold ring
  rw [links_append_bridge,links_append_bridge,h₁,h₂]
  simpa only [List.append_assoc] using
    (List.perm_append_comm (l₁ := links l ++ seam l r) (l₂ := links r ++ seam r l))

theorem Plane.leaves_nonempty (t : Plane X) : t.leaves≠[] := by
  induction t with
  | leaf x => simp [Plane.leaves]
  | node x k hk kids ih =>
    intro h
    have h₀ := ih ⟨0,by omega⟩
    have hh : (kids ⟨0,by omega⟩).leaves∈List.ofFn (fun i : Fin k => (kids i).leaves) :=
      List.mem_ofFn.mpr ⟨⟨0,by omega⟩,rfl⟩
    have hm : (kids ⟨0,by omega⟩).leaves.head?≠none := by
      cases he : (kids ⟨0,by omega⟩).leaves <;> simp_all
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp hm
    have hmem : a∈(kids ⟨0,by omega⟩).leaves := by
      cases he : (kids ⟨0,by omega⟩).leaves with
      | nil => simp [he] at ha
      | cons b l => simpa [he] using Or.inl (show a=b from (by simpa [he] using ha.symm))
    have hp : a∈(Plane.node x k hk kids).leaves :=
      List.mem_flatten.mpr ⟨_,hh,hmem⟩
    rw [h] at hp
    exact List.not_mem_nil hp

theorem Plane.first_leafword (t : Plane X) : t.leaves.head?=some t.first := by
  induction t with
  | leaf _ => rfl
  | node x k hk kids ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Plane.leaves,Plane.first,List.ofFn_succ]
      simp only [List.flatten_cons]
      exact (head_append_nonempty _ _ (Plane.leaves_nonempty (kids 0))).trans (ih _)

theorem Plane.last_leafword (t : Plane X) : t.leaves.getLast?=some t.last := by
  induction t with
  | leaf _ => rfl
  | node x k hk kids ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Plane.leaves,Plane.last,List.ofFn_succ_last,List.flatten_append,List.flatten_singleton]
      exact (last_append_nonempty _ _ (Plane.leaves_nonempty (kids _))).trans (ih _)

def seams (L : List (Plane X)) : List (X×X) :=
  (List.ofFn fun i : Fin (L.length-1) =>
    (L[i.val]'(by omega) |>.last,L[i.val+1]'(by omega) |>.first))

theorem seams_ofFn (k : Nat) (kids : Fin k→Plane X) :
    seams (List.ofFn kids) =
      (List.ofFn fun i : Fin (k-1) =>
        ((kids ⟨i.val,by omega⟩).last,(kids ⟨i.val+1,by omega⟩).first)) := by
  unfold seams
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

theorem seams_cons (a b : Plane X) (l : List (Plane X)) :
    seams (a::b::l)=(a.last,b.first)::seams (b::l) := by
  unfold seams
  simp only [List.length_cons,Nat.add_sub_cancel]
  rw [List.ofFn_succ]
  rfl

theorem forest_chain (l : List (Plane X))
    (hi : ∀ t, t∈l → (links t.leaves).Perm t.leafEdges) :
    (links (l.map Plane.leaves).flatten).Perm
      ((l.map Plane.leafEdges).flatten ++ seams l) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases l with
    | nil =>
      simpa [seams] using hi a List.mem_cons_self
    | cons b l =>
      have hb : seam a.leaves ((b::l).map Plane.leaves).flatten = [(a.last,b.first)] := by
        have hn : ((b::l).map Plane.leaves).flatten.head?=some b.first := by
          simp only [List.map_cons,List.flatten_cons]
          exact (head_append_nonempty _ _ b.leaves_nonempty).trans b.first_leafword
        simp only [seam,a.last_leafword,hn]
      simp only [List.map_cons,List.flatten_cons,seams_cons]
      rw [links_append_bridge]
      change (links a.leaves ++ seam a.leaves ((b::l).map Plane.leaves).flatten ++
        links ((b::l).map Plane.leaves).flatten).Perm _
      rw [hb]
      have ha := hi a List.mem_cons_self
      have hr := ih (fun t ht => hi t (List.mem_cons_of_mem _ ht))
      have h₀ := ha.append (List.Perm.cons (a.last,b.first) hr)
      have hp : ([(a.last,b.first)] ++ ((b::l).map Plane.leafEdges).flatten).Perm
          (((b::l).map Plane.leafEdges).flatten ++ [(a.last,b.first)]) := List.perm_append_comm
      simpa only [List.append_assoc,List.singleton_append,List.map_cons,List.flatten_cons] using
        h₀.trans ((hp.append_right (seams (b::l))).append_left a.leafEdges)

theorem Plane.links_perm_leafEdges (t : Plane X) :
    (links t.leaves).Perm t.leafEdges := by
  induction t with
  | leaf _ => exact .nil
  | node x k hk kids ih =>
    rw [Plane.leaves,Plane.leafEdges]
    have hp := forest_chain (List.ofFn kids) (by
      intro t h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact ih i)
    simpa only [List.map_ofFn,Function.comp_def,seams_ofFn] using hp

def graft (x : X) (l : List (Plane X)) (h : 2≤l.length) : Plane X :=
  .node x l.length h (fun i => l[i.val])

theorem ofFn_apply_getElem {A B : Type} (f : A→B) (l : List A) :
    (List.ofFn fun i : Fin l.length => f l[i.val]) = l.map f := by
  simpa only [List.map_ofFn,Function.comp_def] using
    congrArg (List.map f) (List.ofFn_getElem (xs := l))

theorem graft_vertices (x : X) (l : List (Plane X)) (h : 2≤l.length) :
    (graft x l h).vertices = x::(l.map Plane.vertices).flatten := by
  simp only [graft,Plane.vertices,ofFn_apply_getElem]

theorem graft_leaves (x : X) (l : List (Plane X)) (h : 2≤l.length) :
    (graft x l h).leaves = (l.map Plane.leaves).flatten := by
  simp only [graft,Plane.leaves,ofFn_apply_getElem]

theorem graft_tree (x : X) (l : List (Plane X)) (h : 2≤l.length) :
    (graft x l h).treeEdges = (l.map (fun t => (x,t.root))) ++ (l.map Plane.treeEdges).flatten := by
  unfold graft
  rw [Plane.treeEdges]
  have h₁ := ofFn_apply_getElem (fun t : Plane X => (x,t.root)) l
  have h₂ := ofFn_apply_getElem Plane.treeEdges l
  rw [h₁,h₂]

def joinTree (t u : Plane X) : List (X×X) :=
  (t.root,u.root)::(t.treeEdges++u.treeEdges)

def joinAdj (t u : Plane X) (x y : X) : Prop :=
  From (joinTree t u) x y ∨ From (ring (t.leaves++u.leaves)) x y

theorem from_of_perm {E F : List (X×X)} (h : E.Perm F) (x y : X) :
    From E x y ↔ From F x y :=
  or_congr h.mem_iff h.mem_iff

theorem from_append (E F : List (X×X)) (x y : X) :
    From (E++F) x y ↔ From E x y ∨ From F x y := by
  unfold From
  simp only [List.mem_append]
  grind

theorem from_cons (e : X×X) (l : List (X×X)) (x y : X) :
    From (e::l) x y ↔ From [e] x y ∨ From l x y :=
  from_append [e] l x y

theorem from_singleton_swap (a b x y : X) :
    From [(a,b)] x y ↔ From [(b,a)] x y := by
  unfold From
  simp only [List.mem_singleton,Prod.mk.injEq]
  grind

theorem joinTree_swap (t u : Plane X) (x y : X) :
    From (joinTree t u) x y ↔ From (joinTree u t) x y := by
  change From ([(t.root,u.root)]++(t.treeEdges++u.treeEdges)) x y ↔
    From ([(u.root,t.root)]++(u.treeEdges++t.treeEdges)) x y
  simp only [from_append,from_singleton_swap t.root u.root x y]
  grind

theorem joinAdj_swap (t u : Plane X) (x y : X) :
    joinAdj t u x y ↔ joinAdj u t x y :=
  or_congr (joinTree_swap t u x y) (from_of_perm (ring_rotate _ _) x y)

theorem graft_rotate_vertices (x : X) (pre post : List (Plane X)) (a u : Plane X)
    (h₀ : 2≤(pre++a::post).length) (h₁ : 2≤(post++u::pre).length) :
    ((graft x (pre++a::post) h₀).vertices ++ u.vertices).Perm
      (a.vertices ++ (graft x (post++u::pre) h₁).vertices) := by
  let P := (pre.map Plane.vertices).flatten
  let Q := (post.map Plane.vertices).flatten
  have hh : ([x]++P++a.vertices++Q++u.vertices).Perm
      (a.vertices++[x]++Q++u.vertices++P) := by
    have h := (List.perm_append_comm (l₁ := P) (l₂ := a.vertices++Q++u.vertices)).append_left [x]
    have h' := (List.perm_append_comm (l₁ := [x]) (l₂ := a.vertices)).append_right (Q++u.vertices++P)
    simpa only [List.append_assoc] using h.trans (by simpa only [List.append_assoc] using h')
  simpa only [graft_vertices,List.map_append,List.map_cons,List.flatten_append,
    List.flatten_cons,List.singleton_append,List.cons_append,List.nil_append,List.append_assoc,P,Q] using hh

theorem graft_rotate_tree (x : X) (pre post : List (Plane X)) (a u : Plane X)
    (h₀ : 2≤(pre++a::post).length) (h₁ : 2≤(post++u::pre).length) (p q : X) :
    From (joinTree (graft x (pre++a::post) h₀) u) p q ↔
    From (joinTree a (graft x (post++u::pre) h₁)) p q := by
  change From ([(x,u.root)]++
      ((graft x (pre++a::post) h₀).treeEdges++u.treeEdges)) p q ↔
    From ([(a.root,x)]++(a.treeEdges++(graft x (post++u::pre) h₁).treeEdges)) p q
  simp only [graft_tree,List.map_append,List.map_cons,List.flatten_append,List.flatten_cons]
  simp only [from_append,from_singleton_swap a.root x p q]
  simp only [From,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  grind

theorem graft_rotate_outer (x : X) (pre post : List (Plane X)) (a u : Plane X)
    (h₀ : 2≤(pre++a::post).length) (h₁ : 2≤(post++u::pre).length) (p q : X) :
    From (ring ((graft x (pre++a::post) h₀).leaves++u.leaves)) p q ↔
    From (ring (a.leaves++(graft x (post++u::pre) h₁).leaves)) p q := by
  apply from_of_perm
  simp only [graft_leaves,List.map_append,List.map_cons,List.flatten_append,List.flatten_cons]
  simpa only [List.append_assoc] using
    ring_rotate (pre.map Plane.leaves).flatten (a.leaves++(post.map Plane.leaves).flatten++u.leaves)

structure JoinEq (t u a b : Plane X) : Prop where
  vertices : (t.vertices++u.vertices).Perm (a.vertices++b.vertices)
  tree : ∀ x y, From (joinTree t u) x y ↔ From (joinTree a b) x y
  outer : ∀ x y, From (ring (t.leaves++u.leaves)) x y ↔ From (ring (a.leaves++b.leaves)) x y

theorem JoinEq.refl (t u : Plane X) : JoinEq t u t u :=
  ⟨List.Perm.refl _,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

theorem JoinEq.trans {t u a b c d : Plane X} (h : JoinEq t u a b) (h' : JoinEq a b c d) :
    JoinEq t u c d :=
  ⟨h.vertices.trans h'.vertices,fun x y => (h.tree x y).trans (h'.tree x y),
    fun x y => (h.outer x y).trans (h'.outer x y)⟩

theorem JoinEq.swap (t u : Plane X) : JoinEq t u u t :=
  ⟨List.perm_append_comm,joinTree_swap t u,fun x y => from_of_perm (ring_rotate _ _) x y⟩

theorem JoinEq.descend (x : X) (k : Nat) (hk : 2≤k) (kids : Fin k→Plane X)
    (i : Fin k) (u : Plane X) :
    ∃ w : Plane X, w.root=x ∧ JoinEq (.node x k hk kids) u (kids i) w := by
  have hm : kids i∈List.ofFn kids := List.mem_ofFn.mpr ⟨i,rfl⟩
  obtain ⟨pre,post,he⟩ := List.append_of_mem hm
  have h₀ : 2≤(pre++kids i::post).length := by rw [←he,List.length_ofFn]; exact hk
  have h₁ : 2≤(post++u::pre).length := by
    simp only [List.length_append,List.length_cons] at h₀ ⊢
    omega
  let w := graft x (post++u::pre) h₁
  let t' := graft x (pre++kids i::post) h₀
  let t := Plane.node x k hk kids
  have eV : t.vertices=t'.vertices := by
    change (Plane.node x k hk kids).vertices=(graft x _ h₀).vertices
    rw [graft_vertices,←he,Plane.vertices]
    simp only [List.map_ofFn,Function.comp_def]
  have eL : t.leaves=t'.leaves := by
    change (Plane.node x k hk kids).leaves=(graft x _ h₀).leaves
    rw [graft_leaves,←he,Plane.leaves]
    simp only [List.map_ofFn,Function.comp_def]
  have eE : t.treeEdges=t'.treeEdges := by
    change (Plane.node x k hk kids).treeEdges=(graft x _ h₀).treeEdges
    rw [graft_tree,←he,Plane.treeEdges]
    simp only [List.map_ofFn,Function.comp_def]
  have et : t.root=t'.root := rfl
  refine ⟨w,rfl,?_⟩
  have H : JoinEq t u t' u := by
    constructor
    · rw [eV]
    · intro a b
      simp only [joinTree,et,eE]
    · intro a b
      rw [eL]
  exact H.trans ⟨graft_rotate_vertices x pre post (kids i) u h₀ h₁,
    graft_rotate_tree x pre post (kids i) u h₀ h₁,
    graft_rotate_outer x pre post (kids i) u h₀ h₁⟩

theorem JoinEq.adj {t u a b : Plane X} (h : JoinEq t u a b) (x y : X) :
    joinAdj t u x y ↔ joinAdj a b x y := or_congr (h.tree x y) (h.outer x y)

theorem descends_to_leaf (t u : Plane X) (a : X) (ha : a∈t.leaves) :
    ∃ r : Plane X, JoinEq t u (.leaf a) r := by
  induction t generalizing u with
  | leaf x =>
    have he : a=x := by simpa [Plane.leaves] using ha
    subst a
    exact ⟨u,JoinEq.refl _ _⟩
  | node x k hk kids ih =>
    rw [Plane.leaves] at ha
    obtain ⟨l,hl,he⟩ := List.mem_flatten.mp ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨w,_,h⟩ := JoinEq.descend x k hk kids i u
    obtain ⟨r,h'⟩ := ih i w he
    exact ⟨r,h.trans h'⟩

theorem extract_leaf (t u : Plane X) (a : X) (ha : a∈t.leaves++u.leaves) :
    ∃ r : Plane X, JoinEq t u (.leaf a) r := by
  rcases List.mem_append.mp ha with h|h
  · exact descends_to_leaf t u a h
  · obtain ⟨r,h'⟩ := descends_to_leaf u t a h
    exact ⟨r,(JoinEq.swap t u).trans h'⟩

def SameEdge (a b x y : X) : Prop :=
  (a=x ∧ b=y) ∨ (a=y ∧ b=x)

theorem descends_to_tree_edge (t u : Plane X) (a b : X)
    (he : (a,b)∈t.treeEdges) :
    ∃ l r : Plane X, SameEdge a b l.root r.root ∧ JoinEq t u l r := by
  induction t generalizing u with
  | leaf _ => simp [Plane.treeEdges] at he
  | node x k hk kids ih =>
    rw [Plane.treeEdges] at he
    rcases List.mem_append.mp he with h|h
    · obtain ⟨i,he⟩ := List.mem_ofFn.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      obtain ⟨w,hw,h⟩ := JoinEq.descend x k hk kids i u
      exact ⟨kids i,w,Or.inr ⟨hw.symm,rfl⟩,h⟩
    · obtain ⟨l,hl,hinside⟩ := List.mem_flatten.mp h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      obtain ⟨w,_,h⟩ := JoinEq.descend x k hk kids i u
      obtain ⟨p,q,hpq,h'⟩ := ih i w hinside
      exact ⟨p,q,hpq,h.trans h'⟩

theorem extract_tree_edge (t u : Plane X) (a b : X)
    (he : From (joinTree t u) a b) :
    ∃ l r : Plane X, SameEdge a b l.root r.root ∧ JoinEq t u l r := by
  have step (a b : X) (h : (a,b)∈joinTree t u) :
      ∃ l r : Plane X, SameEdge a b l.root r.root ∧ JoinEq t u l r := by
    rcases List.mem_cons.mp h with h|h
    · have he := Prod.mk.inj h
      exact ⟨t,u,Or.inl he,JoinEq.refl _ _⟩
    · rcases List.mem_append.mp h with h|h
      · exact descends_to_tree_edge t u a b h
      · obtain ⟨l,r,hh,h'⟩ := descends_to_tree_edge u t a b h
        exact ⟨l,r,hh,(JoinEq.swap t u).trans h'⟩
  rcases he with h|h
  · exact step a b h
  · obtain ⟨l,r,hh,h'⟩ := step b a h
    exact ⟨l,r,hh.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩),h'⟩

#print axioms extract_tree_edge
#print axioms extract_leaf
end PlaneBridge
end HalinFringe
