

namespace HalinFringe
namespace PlaneBridge
variable {X : Type}

theorem join_outer_perm (t u : Plane X) :
    (ring (t.leaves++u.leaves)).Perm
      (t.leafEdges++[(t.last,u.first)]++u.leafEdges++[(u.last,t.first)]) := by
  have h₀ : seam t.leaves u.leaves=[(t.last,u.first)] := by
    simp [seam,t.last_leafword,u.first_leafword]
  have h₁ : seam (t.leaves++u.leaves) (t.leaves++u.leaves)=[(u.last,t.first)] := by
    rw [show seam (t.leaves++u.leaves) (t.leaves++u.leaves)=seam u.leaves t.leaves by
      simp only [seam,last_append_nonempty _ _ u.leaves_nonempty,head_append_nonempty _ _ t.leaves_nonempty]]
    simp [seam,u.last_leafword,t.first_leafword]
  rw [ring,links_append_bridge,h₀,h₁]
  exact ((t.links_perm_leafEdges.append_right _).append u.links_perm_leafEdges).append_right _

theorem join_adj_form (t u : Plane X) (a b : X) :
    joinAdj t u a b ↔
      SameEdge a b t.root u.root ∨ From (t.treeEdges++t.leafEdges) a b ∨
      From (u.treeEdges++u.leafEdges) a b ∨ SameEdge a b t.last u.first ∨
      SameEdge a b u.last t.first := by
  unfold joinAdj
  rw [from_of_perm (join_outer_perm t u)]
  change (From ([(t.root,u.root)]++(t.treeEdges++u.treeEdges)) a b ∨ _) ↔ _
  simp only [from_append]
  simp only [From,List.mem_singleton,SameEdge,Prod.mk.injEq]
  grind

theorem same_symm {a b c d : X} : SameEdge a b c d ↔ SameEdge c d a b := by
  unfold SameEdge
  grind

theorem same_flip {a b c d : X} : SameEdge a b c d ↔ SameEdge b a c d := by
  unfold SameEdge
  grind

theorem same_refl (a b : X) : SameEdge a b a b := Or.inl ⟨rfl,rfl⟩

theorem same_trans {a b c d e f : X} :
    SameEdge a b c d → SameEdge c d e f → SameEdge a b e f := by
  unfold SameEdge
  grind

def erased (t u : Plane X) (a b x y : X) : Prop :=
  joinAdj t u x y ∧ ¬ SameEdge a b x y

theorem erased_join_iff {t u v w : Plane X} (h : JoinEq t u v w) (a b x y : X) :
    erased t u a b x y ↔ erased v w a b x y :=
  and_congr (h.adj x y) Iff.rfl

theorem erased_mark_iff (t u : Plane X) {a b c d : X} (h : SameEdge a b c d) (x y : X) :
    erased t u a b x y ↔ erased t u c d x y := by
  refine and_congr Iff.rfl (not_congr ?_)
  exact ⟨fun h' => same_trans (same_symm.mp h) h', fun h' => same_trans h h'⟩

theorem root_first_different (t : Plane X) (hn : t.vertices.Nodup) (ht : t.forget≠.leaf) :
    t.root≠t.first := by
  intro he
  have h := t.label_inj hn [] _ t.root_address t.first_address (by
    change t.root=t.label (HalinFringe.first t.forget)
    rwa [t.label_first])
  cases t with
  | leaf x => exact ht rfl
  | node x k hk kids => cases h

theorem root_last_different (t : Plane X) (hn : t.vertices.Nodup) (ht : t.forget≠.leaf) :
    t.root≠t.last := by
  intro he
  have h := t.label_inj hn [] _ t.root_address t.last_address (by
    change t.root=t.label (HalinFringe.last t.forget)
    rwa [t.label_last])
  cases t with
  | leaf x => exact ht rfl
  | node x k hk kids => cases h

theorem first_mem_vertices (t : Plane X) : t.first∈t.vertices := by
  rw [←t.label_first]
  exact t.label_mem _ t.first_address

theorem last_mem_vertices (t : Plane X) : t.last∈t.vertices := by
  rw [←t.label_last]
  exact t.label_mem _ t.last_address

theorem root_mem_vertices (t : Plane X) : t.root∈t.vertices := t.label_mem [] t.root_address

def splitLabel (t u : Plane X) : V→X
  | 0::l => t.label l
  | 1::l => u.label l
  | _ => t.root

def Supported (t u : Plane X) (p : V) : Prop :=
  (∃ q, p=0::q ∧ q∈t.addresses) ∨ (∃ q, p=1::q ∧ q∈u.addresses)

theorem split_literal_support (t u : Plane X) (x y : V)
    (h : (x,y)∈splitEdges t.forget u.forget) :
    Supported t u x ∧ Supported t u y := by
  simp only [splitEdges,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (h|h)|(h|h)
  · have he := Prod.mk.inj h
    exact ⟨Or.inl ⟨_,he.1,t.last_address⟩,Or.inr ⟨_,he.2,u.first_address⟩⟩
  · have he := Prod.mk.inj h
    exact ⟨Or.inr ⟨_,he.1,u.last_address⟩,Or.inl ⟨_,he.2,t.first_address⟩⟩
  · obtain ⟨⟨a,b⟩,hh,he⟩ := List.mem_map.mp h
    have hd := Prod.mk.inj he
    have hs := t.literal_support _ _ hh
    exact ⟨Or.inl ⟨_,hd.1.symm,hs.1⟩,Or.inl ⟨_,hd.2.symm,hs.2⟩⟩
  · obtain ⟨⟨a,b⟩,hh,he⟩ := List.mem_map.mp h
    have hd := Prod.mk.inj he
    have hs := u.literal_support _ _ hh
    exact ⟨Or.inr ⟨_,hd.1.symm,hs.1⟩,Or.inr ⟨_,hd.2.symm,hs.2⟩⟩

theorem splitLabel_inj (t u : Plane X) (hn : (t.vertices++u.vertices).Nodup)
    (x y : V) (hx : Supported t u x) (hy : Supported t u y)
    (he : splitLabel t u x=splitLabel t u y) : x=y := by
  obtain ⟨ht,hu,hcross⟩ := List.nodup_append.mp hn
  rcases hx with ⟨p,rfl,hp⟩|⟨p,rfl,hp⟩ <;> rcases hy with ⟨q,rfl,hq⟩|⟨q,rfl,hq⟩
  · exact congrArg (0::·) (t.label_inj ht p q hp hq he)
  · exact False.elim (hcross _ (t.label_mem _ hp) _ (u.label_mem _ hq) he)
  · exact False.elim (hcross _ (t.label_mem _ hq) _ (u.label_mem _ hp) he.symm)
  · exact congrArg (1::·) (u.label_inj hu p q hp hq he)

theorem split_literal_embed (t u : Plane X) (hn : (t.vertices++u.vertices).Nodup)
    (ht : t.forget≠.leaf ∨ u.forget≠.leaf) (x y : V)
    (h : (x,y)∈splitEdges t.forget u.forget) :
    erased t u t.root u.root (splitLabel t u x) (splitLabel t u y) := by
  obtain ⟨hT,hU,hcross⟩ := List.nodup_append.mp hn
  simp only [splitEdges,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (h|h)|(h|h)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    change erased t u t.root u.root (t.label (HalinFringe.last t.forget))
      (u.label (HalinFringe.first u.forget))
    rw [t.label_last,u.label_first]
    refine ⟨(join_adj_form t u _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl (same_refl _ _))))),?_⟩
    rintro (⟨he,he'⟩|⟨he,he'⟩)
    · exact ht.elim (fun h => root_last_different t hT h he)
        (fun h => root_first_different u hU h he')
    · exact hcross _ (root_mem_vertices t) _ (first_mem_vertices u) he
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    change erased t u t.root u.root (u.label (HalinFringe.last u.forget))
      (t.label (HalinFringe.first t.forget))
    rw [u.label_last,t.label_first]
    refine ⟨(join_adj_form t u _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (same_refl _ _))))),?_⟩
    rintro (⟨he,he'⟩|⟨he,he'⟩)
    · exact hcross _ (root_mem_vertices t) _ (last_mem_vertices u) he
    · exact ht.elim (fun h => root_first_different t hT h he)
        (fun h => root_last_different u hU h he')
  · obtain ⟨⟨p,q⟩,he,hpq⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpq
    change erased t u t.root u.root (t.label p) (t.label q)
    have hs := t.literal_support p q he
    refine ⟨(join_adj_form t u _ _).mpr
      (Or.inr (Or.inl (Or.inl (t.literal_edge p q he)))),?_⟩
    rintro (⟨_,he⟩|⟨_,he⟩)
    · exact hcross _ (t.label_mem _ hs.2) _ (root_mem_vertices u) he.symm
    · exact hcross _ (t.label_mem _ hs.1) _ (root_mem_vertices u) he.symm
  · obtain ⟨⟨p,q⟩,he,hpq⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpq
    change erased t u t.root u.root (u.label p) (u.label q)
    have hs := u.literal_support p q he
    refine ⟨(join_adj_form t u _ _).mpr
      (Or.inr (Or.inr (Or.inl (Or.inl (u.literal_edge p q he))))),?_⟩
    rintro (⟨he,_⟩|⟨he,_⟩)
    · exact hcross _ (root_mem_vertices t) _ (u.label_mem _ hs.1) he
    · exact hcross _ (root_mem_vertices t) _ (u.label_mem _ hs.2) he

theorem erased_symmetric (t u : Plane X) (a b x y : X) :
    erased t u a b x y → erased t u a b y x :=
  fun h => ⟨h.1.elim (fun h => Or.inl (Or.symm h)) (fun h => Or.inr (Or.symm h)),
    fun he => h.2 (he.elim (fun h => Or.inr h) (fun h => Or.inl h))⟩

theorem split_embed (t u : Plane X) (hn : (t.vertices++u.vertices).Nodup)
    (ht : t.forget≠.leaf ∨ u.forget≠.leaf) (x y : V) :
    splitAdj t.forget u.forget x y →
      erased t u t.root u.root (splitLabel t u x) (splitLabel t u y) := by
  intro h
  exact h.elim (split_literal_embed t u hn ht x y)
    (fun h => erased_symmetric t u _ _ _ _ (split_literal_embed t u hn ht y x h))

theorem split_active (t u : Plane X) (x : V) :
    Active (splitAdj t.forget u.forget) x → Supported t u x := by
  rintro ⟨y,h⟩
  exact h.elim (fun h => (split_literal_support t u x y h).1)
    (fun h => (split_literal_support t u y x h).2)

theorem nontrivial_of_join_order (t u : Plane X) (hord : 3≤(t.vertices++u.vertices).length) :
    t.forget≠.leaf ∨ u.forget≠.leaf := by
  cases t <;> cases u
  · simp [Plane.vertices] at hord
  · exact Or.inr (by simp [Plane.forget])
  · exact Or.inl (by simp [Plane.forget])
  · exact Or.inl (by simp [Plane.forget])

theorem split_erased_cycle (t u : Plane X) (hn : (t.vertices++u.vertices).Nodup)
    (hord : 3≤(t.vertices++u.vertices).length) :
    GraphCycle (erased t u t.root u.root) 4 ∨ GraphCycle (erased t u t.root u.root) 8 := by
  have ht := nontrivial_of_join_order t u hord
  exact removed_edge_model_embeds_short_cycle (.tree t.forget u.forget ht)
    (erased t u t.root u.root) (splitLabel t u) (split_embed t u hn ht)
    (fun x y hx hy => splitLabel_inj t u hn x y (split_active t u x hx) (split_active t u y hy))

theorem arbitrary_tree_edge (t u : Plane X) (hn : (t.vertices++u.vertices).Nodup)
    (hord : 3≤(t.vertices++u.vertices).length) (a b : X)
    (he : From (joinTree t u) a b) :
    GraphCycle (erased t u a b) 4 ∨ GraphCycle (erased t u a b) 8 := by
  obtain ⟨l,r,hr,hJ⟩ := extract_tree_edge t u a b he
  have H := split_erased_cycle l r (hJ.vertices.nodup hn)
    (by rw [←hJ.vertices.length_eq]; exact hord)
  have transport (n : Nat) (h : GraphCycle (erased l r l.root r.root) n) :
      GraphCycle (erased t u a b) n := by
    obtain ⟨x,lx,hn,hh,hl,hd,hw⟩ := h
    refine ⟨x,lx,hn,hh,hl,hd,?_⟩
    have h := trace_map (erased l r l.root r.root) (erased t u a b) (fun x => x)
      (fun x y h => (erased_join_iff hJ a b x y).mpr ((erased_mark_iff l r hr x y).mpr h)) _ hw
    simpa using h
  exact H.elim (fun h => Or.inl (transport _ h)) (fun h => Or.inr (transport _ h))

#print axioms arbitrary_tree_edge
theorem words_head_mem (l : List X) (x : X) (h : l.head?=some x) : x∈l := by
  cases l with
  | nil => simp at h
  | cons a l =>
    exact List.mem_cons.mpr (Or.inl (by simpa using h.symm))

theorem words_last_mem (l : List X) (x : X) (h : l.getLast?=some x) : x∈l :=
  List.mem_reverse.mp (words_head_mem l.reverse x (by simpa using h))

theorem links_support (l : List X) (x y : X) (h : (x,y)∈links l) :
    x∈l ∧ y∈l := by
  induction l with
  | nil => simp [links] at h
  | cons a l ih =>
    cases l with
    | nil => simp [links] at h
    | cons b l =>
      rcases List.mem_cons.mp h with he|he
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self⟩
      · have hs := ih he
        exact ⟨List.mem_cons_of_mem _ hs.1,List.mem_cons_of_mem _ hs.2⟩

theorem ring_support (l : List X) (x y : X) (h : (x,y)∈ring l) :
    x∈l ∧ y∈l := by
  rcases List.mem_append.mp h with h|h
  · exact links_support l x y h
  · unfold seam at h
    split at h
    · rename_i a b ha hb
      have he : (x,y)=(a,b) := by simpa using h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨words_last_mem _ _ ha,words_head_mem _ _ hb⟩
    · simp at h

theorem Plane.leaf_vertex (p : Plane X) (x : X) (h : x∈p.leaves) : x∈p.vertices := by
  induction p with
  | leaf _ => exact h
  | node a k hk kids ih =>
    obtain ⟨lz,hl,hx⟩ := List.mem_flatten.mp h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
    exact List.mem_cons_of_mem _ (List.mem_flatten.mpr
      ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,ih i hx⟩)

theorem Plane.outer_incidence (a b : X) (t : Plane X)
    (hn : (a::t.vertices).Nodup) (he : From (ring ((Plane.leaf a).leaves++t.leaves)) a b) :
    b=t.first ∨ b=t.last := by
  rw [from_of_perm (join_outer_perm (.leaf a) t)] at he
  have hnot := (List.nodup_cons.mp hn).1
  have hsupport (x y : X) (h : (x,y)∈t.leafEdges) : x∈t.vertices ∧ y∈t.vertices := by
    have hs := links_support _ _ _ (t.links_perm_leafEdges.mem_iff.mpr h)
    exact ⟨t.leaf_vertex _ hs.1,t.leaf_vertex _ hs.2⟩
  simp only [Plane.leafEdges,Plane.first,Plane.last,List.nil_append,from_append] at he
  simp only [From,List.mem_singleton,Prod.mk.injEq] at he
  rcases he with ((h|h)|h)|h
  · exact Or.inl h.2
  · exact False.elim (hnot (h.2.symm ▸ first_mem_vertices t))
  · rcases h with h|h
    · exact False.elim (hnot (hsupport _ _ h).1)
    · exact False.elim (hnot (hsupport _ _ h).2)
  · rcases h with h|h
    · exact False.elim (hnot (h.1.symm ▸ last_mem_vertices t))
    · exact Or.inr h.1

def slitLabel (a : X) (t : Plane X) : V→X
  | 0::q => t.label q
  | _ => a

def SlitSupported (t : Plane X) (w : V) : Prop :=
  w=[] ∨ ∃ q, w=0::q ∧ q∈t.addresses

theorem slit_literal_support (t : Plane X) (s : Bool) (x y : V)
    (h : (x,y)∈slitEdges t.forget s) :
    SlitSupported t x ∧ SlitSupported t y := by
  simp only [slitEdges,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (h|h)|h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨Or.inl rfl,Or.inr ⟨[],rfl,t.root_address⟩⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨Or.inl rfl,Or.inr ⟨_,rfl,by cases s; exact t.first_address; exact t.last_address⟩⟩
  · obtain ⟨⟨p,q⟩,hh,he⟩ := List.mem_map.mp h
    have h' := Prod.mk.inj he
    have hs := t.literal_support p q hh
    exact ⟨Or.inr ⟨_,h'.1.symm,hs.1⟩,Or.inr ⟨_,h'.2.symm,hs.2⟩⟩

theorem slit_active_support (t : Plane X) (s : Bool) (x : V) :
    Active (slitAdj t.forget s) x → SlitSupported t x := by
  rintro ⟨y,h⟩
  exact h.elim (fun h => (slit_literal_support t s x y h).1)
    (fun h => (slit_literal_support t s y x h).2)

theorem slitLabel_inj (a : X) (t : Plane X) (hn : (a::t.vertices).Nodup)
    (x y : V) (hx : SlitSupported t x) (hy : SlitSupported t y)
    (he : slitLabel a t x=slitLabel a t y) : x=y := by
  obtain ⟨hm,ht⟩ := List.nodup_cons.mp hn
  rcases hx with rfl|⟨p,rfl,hp⟩ <;> rcases hy with rfl|⟨q,rfl,hq⟩
  · rfl
  · exact False.elim (hm ((show t.label q=a from he.symm) ▸ t.label_mem _ hq))
  · exact False.elim (hm ((show t.label p=a from he) ▸ t.label_mem _ hp))
  · exact congrArg (0::·) (t.label_inj ht p q hp hq he)

def kept (s : Bool) (t : Plane X) : X := if s then t.last else t.first
def dead (s : Bool) (t : Plane X) : X := if s then t.first else t.last

theorem dead_mem (s : Bool) (t : Plane X) : dead s t∈t.vertices := by
  cases s
  · exact last_mem_vertices t
  · exact first_mem_vertices t

theorem kept_mem (s : Bool) (t : Plane X) : kept s t∈t.vertices := by
  cases s
  · exact first_mem_vertices t
  · exact last_mem_vertices t

theorem kept_neq_dead (s : Bool) (t : Plane X) (hn : t.vertices.Nodup) (ht : t.forget≠.leaf) :
    kept s t≠dead s t := by
  cases s
  · exact t.first_last_neq hn ht
  · exact fun h => t.first_last_neq hn ht h.symm

theorem root_neq_dead (s : Bool) (t : Plane X) (hn : t.vertices.Nodup) (ht : t.forget≠.leaf) :
    t.root≠dead s t := by
  cases s
  · exact root_last_different t hn ht
  · exact root_first_different t hn ht

theorem slit_literal_embed (a : X) (t : Plane X) (hn : (a::t.vertices).Nodup)
    (ht : t.forget≠.leaf) (s : Bool) (x y : V)
    (h : (x,y)∈slitEdges t.forget s) :
    erased (.leaf a) t a (dead s t) (slitLabel a t x) (slitLabel a t y) := by
  obtain ⟨hm,hT⟩ := List.nodup_cons.mp hn
  simp only [slitEdges,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (h|h)|h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    change erased (.leaf a) t a (dead s t) a t.root
    refine ⟨(join_adj_form (.leaf a) t _ _).mpr (Or.inl (same_refl _ _)),?_⟩
    rintro (⟨_,h⟩|⟨h,_⟩)
    · exact root_neq_dead s t hT ht h.symm
    · exact hm (h.symm ▸ root_mem_vertices t)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    change erased (.leaf a) t a (dead s t) a (t.label (endLeaf s t.forget))
    have hx : t.label (endLeaf s t.forget)=kept s t := by
      cases s
      · exact t.label_first
      · exact t.label_last
    rw [hx]
    refine ⟨?_,?_⟩
    · apply (join_adj_form (.leaf a) t _ _).mpr
      cases s
      · exact Or.inr (Or.inr (Or.inr (Or.inl (same_refl _ _))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))
    · rintro (⟨_,h⟩|⟨h,_⟩)
      · exact kept_neq_dead s t hT ht h.symm
      · exact hm (h.symm ▸ kept_mem s t)
  · obtain ⟨⟨p,q⟩,hh,he⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    change erased (.leaf a) t a (dead s t) (t.label p) (t.label q)
    have hsup := t.literal_support p q hh
    refine ⟨(join_adj_form (.leaf a) t _ _).mpr
      (Or.inr (Or.inr (Or.inl (Or.inl (t.literal_edge p q hh))))),?_⟩
    rintro (⟨h,_⟩|⟨h,_⟩)
    · exact hm (h.symm ▸ t.label_mem _ hsup.1)
    · exact hm (h.symm ▸ t.label_mem _ hsup.2)

theorem slit_embed (a : X) (t : Plane X) (hn : (a::t.vertices).Nodup)
    (ht : t.forget≠.leaf) (s : Bool) (x y : V) :
    slitAdj t.forget s x y →
      erased (.leaf a) t a (dead s t) (slitLabel a t x) (slitLabel a t y) := by
  intro h
  exact h.elim (slit_literal_embed a t hn ht s x y)
    (fun h => erased_symmetric (.leaf a) t _ _ _ _ (slit_literal_embed a t hn ht s y x h))

theorem slit_erased_cycle (a : X) (t : Plane X) (hn : (a::t.vertices).Nodup)
    (ht : t.forget≠.leaf) (s : Bool) :
    GraphCycle (erased (.leaf a) t a (dead s t)) 4 ∨
    GraphCycle (erased (.leaf a) t a (dead s t)) 8 :=
  removed_edge_model_embeds_short_cycle (.exterior t.forget ht s)
    _ (slitLabel a t) (slit_embed a t hn ht s)
    (fun x y hx hy => slitLabel_inj a t hn x y (slit_active_support t s x hx)
      (slit_active_support t s y hy))

theorem arbitrary_outer_edge (t u : Plane X) (hn : (t.vertices++u.vertices).Nodup)
    (hord : 3≤(t.vertices++u.vertices).length) (a b : X)
    (he : From (ring (t.leaves++u.leaves)) a b) :
    GraphCycle (erased t u a b) 4 ∨ GraphCycle (erased t u a b) 8 := by
  have ha := he.elim (fun h => (ring_support _ _ _ h).1)
    (fun h => (ring_support _ _ _ h).2)
  obtain ⟨r,hJ⟩ := extract_leaf t u a ha
  have hn' : (a::r.vertices).Nodup := hJ.vertices.nodup hn
  have ht : r.forget≠.leaf :=
    (nontrivial_of_join_order (.leaf a) r (by rw [←hJ.vertices.length_eq]; exact hord)).resolve_left
      (fun h => h rfl)
  have hb := Plane.outer_incidence a b r hn' ((hJ.outer a b).mp he)
  have hex : ∃ s, b=dead s r := hb.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
  obtain ⟨s,hs⟩ := hex
  have H := slit_erased_cycle a r hn' ht s
  have transport (n : Nat) (h : GraphCycle (erased (.leaf a) r a (dead s r)) n) :
      GraphCycle (erased t u a b) n := by
    obtain ⟨x,lx,hn,hh,hl,hd,hw⟩ := h
    refine ⟨x,lx,hn,hh,hl,hd,?_⟩
    have hm := trace_map (erased (.leaf a) r a (dead s r)) (erased t u a b) (fun x => x)
      (fun x y h => (erased_join_iff hJ a b x y).mpr (hs.symm ▸ h)) _ hw
    simpa using hm
  exact H.elim (fun h => Or.inl (transport _ h)) (fun h => Or.inr (transport _ h))

/-- A standalone labelled plane Halin representation. The leaf root
is arbitrary; the theorem permits erasing any edge of the graph. -/
structure Halin (X : Type) where
  firstLeaf : X
  rest : Plane X
  nodup : (firstLeaf :: rest.vertices).Nodup
  nontrivial : rest.forget≠.leaf

def Halin.adj (H : Halin X) : X→X→Prop :=
  joinAdj (.leaf H.firstLeaf) H.rest

def Halin.without (H : Halin X) (a b : X) : X→X→Prop :=
  erased (.leaf H.firstLeaf) H.rest a b

theorem Plane.vertices_nonleaf (r : Plane X) (ht : r.forget≠.leaf) :
    2≤r.vertices.length := by
  cases r with
  | leaf _ => exact False.elim (ht rfl)
  | node x k hk kids =>
    rw [Plane.vertices,List.length_cons]
    have hmm : (kids ⟨0,by omega⟩).root∈
        (List.ofFn fun i : Fin k => (kids i).vertices).flatten :=
      List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨⟨0,by omega⟩,rfl⟩,root_mem_vertices _⟩
    have := List.length_pos_of_mem hmm
    omega

/-- Every edge deletion of a standalone labelled plane-tree-plus-
cyclically-ordered-leaves Halin graph preserves a C4 or C8. -/
theorem Halin.without_edge_short_cycle (H : Halin X) (a b : X) (he : H.adj a b) :
    GraphCycle (H.without a b) 4 ∨ GraphCycle (H.without a b) 8 := by
  have hord : 3≤((Plane.leaf H.firstLeaf).vertices ++ H.rest.vertices).length := by
    have := H.rest.vertices_nonleaf H.nontrivial
    simp [Plane.vertices]
    omega
  rcases he with he|he
  · exact arbitrary_tree_edge (.leaf H.firstLeaf) H.rest H.nodup hord a b he
  · exact arbitrary_outer_edge (.leaf H.firstLeaf) H.rest H.nodup hord a b he

#print axioms arbitrary_outer_edge
#print axioms Halin.without_edge_short_cycle
end PlaneBridge
end HalinFringe
