

namespace HalinFringe
namespace PlaneBridge

/-- An ordered rooted tree with independently supplied vertex labels.
A nonleaf has at least two ordered children. -/
inductive Plane (X : Type) where
  | leaf (x : X)
  | node (x : X) (k : Nat) (hk : 2≤k) (kids : Fin k → Plane X)

variable {X : Type}

def Plane.root : Plane X → X
  | .leaf x => x
  | .node x _ _ _ => x

def Plane.first : Plane X → X
  | .leaf x => x
  | .node _ _ hk kids => (kids ⟨0,by omega⟩).first
termination_by structural t => t

def Plane.last : Plane X → X
  | .leaf x => x
  | .node _ k hk kids => (kids ⟨k-1,by omega⟩).last
termination_by structural t => t

def Plane.treeEdges : Plane X → List (X × X)
  | .leaf _ => []
  | .node x k _ kids =>
    (List.ofFn fun i : Fin k => (x,(kids i).root)) ++
    (List.ofFn fun i : Fin k => (kids i).treeEdges).flatten
termination_by structural t => t

def Plane.leafEdges : Plane X → List (X × X)
  | .leaf _ => []
  | .node _ k _ kids =>
    (List.ofFn fun i : Fin k => (kids i).leafEdges).flatten ++
    (List.ofFn fun i : Fin (k-1) =>
      ((kids ⟨i.val,by omega⟩).last,(kids ⟨i.val+1,by omega⟩).first))
termination_by structural t => t

def Plane.leaves : Plane X → List X
  | .leaf x => [x]
  | .node _ k _ kids => (List.ofFn fun i : Fin k => (kids i).leaves).flatten
termination_by structural t => t

def Plane.vertices : Plane X → List X
  | .leaf x => [x]
  | .node x k _ kids => x :: (List.ofFn fun i : Fin k => (kids i).vertices).flatten
termination_by structural t => t

def Plane.forget : Plane X → Tree
  | .leaf _ => .leaf
  | .node _ k hk kids => .fork k hk (fun i => (kids i).forget)
termination_by structural t => t

def Plane.label (t : Plane X) : V → X
  | [] => t.root
  | i::p => match t with
      | .leaf x => x
      | .node x k _ kids => if hi : i<k then (kids ⟨i,hi⟩).label p else x
termination_by structural p => p

def Plane.addresses : Plane X → List V
  | .leaf _ => [[]]
  | .node _ k _ kids =>
      [] :: (List.ofFn fun i : Fin k => (kids i).addresses.map (i.val::·)).flatten
termination_by structural t => t

theorem Plane.label_child (x : X) (k : Nat) (hk : 2≤k) (kids : Fin k → Plane X)
    (i : Fin k) (p : V) :
    (Plane.node x k hk kids).label (i.val::p) = (kids i).label p := by
  simp [Plane.label,i.isLt]

theorem Plane.label_first (t : Plane X) : t.label (HalinFringe.first t.forget)=t.first := by
  induction t with
  | leaf x => rfl
  | node x k hk kids ih =>
    rw [Plane.forget,HalinFringe.first,Plane.first]
    exact (Plane.label_child x k hk kids ⟨0,by omega⟩ _).trans (ih _)

theorem Plane.label_last (t : Plane X) : t.label (HalinFringe.last t.forget)=t.last := by
  induction t with
  | leaf x => rfl
  | node x k hk kids ih =>
    rw [Plane.forget,HalinFringe.last,Plane.last]
    exact (Plane.label_child x k hk kids ⟨k-1,by omega⟩ _).trans (ih _)

def From (E : List (X × X)) (x y : X) : Prop := (x,y)∈E ∨ (y,x)∈E

theorem Plane.literal_edge (t : Plane X) (a b : V)
    (h : (a,b)∈fringeEdges t.forget) :
    (t.label a,t.label b)∈t.treeEdges++t.leafEdges := by
  induction t generalizing a b with
  | leaf x => simp [Plane.forget,fringeEdges] at h
  | node x k hk kids ih =>
    rw [Plane.forget,fringeEdges] at h
    simp only [List.mem_append] at h
    rcases h with (h|h)|h
    · obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
      have he := Prod.mk.inj hi
      obtain ⟨rfl,rfl⟩ := he
      rw [Plane.treeEdges,Plane.leafEdges]
      simp only [List.mem_append]
      exact Or.inl (Or.inl (List.mem_ofFn.mpr ⟨i, by
        simp [Plane.label,Plane.root]⟩))
    · obtain ⟨es,hes,he⟩ := List.mem_flatten.mp h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hes
      obtain ⟨⟨p,q⟩,hp,hpair⟩ := List.mem_map.mp he
      have he := Prod.mk.inj hpair
      obtain ⟨rfl,rfl⟩ := he
      have hh := ih i p q hp
      rw [Plane.label_child,Plane.label_child,Plane.treeEdges,Plane.leafEdges]
      simp only [List.mem_append] at hh ⊢
      refine hh.elim (fun h => Or.inl (Or.inr ?_)) (fun h => Or.inr (Or.inl ?_))
      · exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩
      · exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩
    · obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
      have he := Prod.mk.inj hi
      obtain ⟨rfl,rfl⟩ := he
      rw [Plane.label_child x k hk kids ⟨i.val,by omega⟩ _,
        Plane.label_child x k hk kids ⟨i.val+1,by omega⟩ _,Plane.label_last,Plane.label_first]
      rw [Plane.treeEdges,Plane.leafEdges]
      simp only [List.mem_append]
      exact Or.inr (Or.inr (List.mem_ofFn.mpr ⟨i,rfl⟩))

theorem Plane.label_adj (t : Plane X) (a b : V) :
    Adj t.forget a b → From (t.treeEdges++t.leafEdges) (t.label a) (t.label b) :=
  fun h => h.elim (fun h => Or.inl (t.literal_edge a b h))
                  (fun h => Or.inr (t.literal_edge b a h))

theorem Plane.root_address (t : Plane X) : ([] : V)∈t.addresses := by
  cases t <;> exact List.mem_cons_self

theorem Plane.child_address (x : X) (k : Nat) (hk : 2≤k) (kids : Fin k → Plane X)
    (i : Fin k) (p : V) (hp : p∈(kids i).addresses) :
    (i.val::p)∈(Plane.node x k hk kids).addresses := by
  rw [Plane.addresses]
  exact List.mem_cons_of_mem _ (List.mem_flatten.mpr
    ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_map.mpr ⟨p,hp,rfl⟩⟩)

theorem Plane.first_address (t : Plane X) : HalinFringe.first t.forget∈t.addresses := by
  induction t with
  | leaf _ => exact List.mem_cons_self
  | node x k hk kids ih => exact Plane.child_address x k hk kids ⟨0,by omega⟩ _ (ih _)

theorem Plane.last_address (t : Plane X) : HalinFringe.last t.forget∈t.addresses := by
  induction t with
  | leaf _ => exact List.mem_cons_self
  | node x k hk kids ih => exact Plane.child_address x k hk kids ⟨k-1,by omega⟩ _ (ih _)

theorem Plane.literal_support (t : Plane X) (a b : V)
    (h : (a,b)∈fringeEdges t.forget) : a∈t.addresses ∧ b∈t.addresses := by
  induction t generalizing a b with
  | leaf x => simp [Plane.forget,fringeEdges] at h
  | node x k hk kids ih =>
    rw [Plane.forget,fringeEdges] at h
    simp only [List.mem_append] at h
    rcases h with (h|h)|h
    · obtain ⟨i,he⟩ := List.mem_ofFn.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨Plane.root_address _,Plane.child_address x k hk kids i [] (Plane.root_address _)⟩
    · obtain ⟨es,hes,he⟩ := List.mem_flatten.mp h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hes
      obtain ⟨⟨p,q⟩,hp,hpair⟩ := List.mem_map.mp he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpair
      exact ⟨Plane.child_address x k hk kids i p (ih i p q hp).1,
        Plane.child_address x k hk kids i q (ih i p q hp).2⟩
    · obtain ⟨i,he⟩ := List.mem_ofFn.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨Plane.child_address x k hk kids ⟨i.val,by omega⟩ _ (Plane.last_address _),
        Plane.child_address x k hk kids ⟨i.val+1,by omega⟩ _ (Plane.first_address _)⟩

theorem Plane.adj_support (t : Plane X) (a b : V) (h : Adj t.forget a b) :
    a∈t.addresses ∧ b∈t.addresses :=
  h.elim (t.literal_support a b) (fun h => And.symm (t.literal_support b a h))

theorem Plane.map_addresses (t : Plane X) : t.addresses.map t.label=t.vertices := by
  induction t with
  | leaf x => rfl
  | node x k hk kids ih =>
    rw [Plane.addresses,Plane.vertices]
    simp only [List.map_cons,List.map_flatten,List.map_ofFn]
    congr 1
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    change ((kids i).addresses.map (i.val::·)).map (Plane.node x k hk kids).label =
      (kids i).vertices
    rw [List.map_map,←ih i]
    congr 1
    funext p
    exact Plane.label_child x k hk kids i p

theorem injective_on_of_nodup_map {A B : Type} (f : A → B) (l : List A)
    (h : (l.map f).Nodup) (x y : A) (hx : x∈l) (hy : y∈l) (he : f x=f y) : x=y := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    have h' := List.nodup_cons.mp h
    rcases List.mem_cons.mp hx with hx'|hx <;> rcases List.mem_cons.mp hy with hy'|hy
    · exact hx'.trans hy'.symm
    · exact False.elim (h'.1 (List.mem_map.mpr ⟨y,hy,he.symm.trans (congrArg f hx')⟩))
    · exact False.elim (h'.1 (List.mem_map.mpr ⟨x,hx,he.trans (congrArg f hy')⟩))
    · exact ih h'.2 hx hy

theorem Plane.label_inj (t : Plane X) (h : t.vertices.Nodup) (x y : V)
    (hx : x∈t.addresses) (hy : y∈t.addresses) (he : t.label x=t.label y) : x=y :=
  injective_on_of_nodup_map t.label t.addresses (t.map_addresses ▸ h) x y hx hy he

theorem Plane.label_mem (t : Plane X) (x : V) (h : x∈t.addresses) :
    t.label x∈t.vertices := by
  rw [←t.map_addresses]
  exact List.mem_map.mpr ⟨x,h,rfl⟩

theorem Plane.first_last_neq (t : Plane X) (hn : t.vertices.Nodup) (ht : t.forget≠.leaf) :
    t.first≠t.last := by
  intro he
  have h := t.label_inj hn _ _ t.first_address t.last_address (by rw [t.label_first,t.label_last,he])
  cases t with
  | leaf x => exact ht rfl
  | node x k hk kids =>
    have hh := (List.cons.inj h).1
    omega

end PlaneBridge
end HalinFringe
