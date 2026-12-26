import MathProofs.Erdos151.Wheel

/-! Removing one vertex from a cubic link of size at most twelve
cannot separate its neighbors. Apply this at the rim of a wheel. -/

noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {p a b : V}

/-- A side of a separation after removing p needs six vertices.
Two adjacent vertices on that side miss p, and hence have disjoint
three-element neighborhoods entirely on the side. -/
theorem link_side (core : Core G F) (hk : G.CliqueFree 4) (cub : Cubic F)
    (pa : F.Adj p a) (H : V → Prop)
    (yes : ∃ z, F.Adj a z ∧ F.Adj p z ∧ H z)
    (no : ∃ z, F.Adj a z ∧ F.Adj p z ∧ ¬ H z)
    (closed : ∀ x y, F.Adj a x → F.Adj a y → x ≠ p → y ≠ p → F.Adj x y → H x → H y) :
    6 ≤ ((neighborsIn F univ a).erase p |>.filter H).card := by
  let L := neighborsIn F univ a
  let N := neighborsIn F L
  let S := (L.erase p).filter H
  have pm : p ∈ L := mem_neighbors.mpr ⟨mem_univ _,pa.symm⟩
  have tf := core.link_triangle hk a
  have sz {x : V} (e : F.Adj a x) : (N x).card = 3 :=
    (link_degree F a x).trans (cub e)
  have sub {x : V} (ax : F.Adj a x) (ne : x ≠ p) (lost : ¬ F.Adj p x) (hx : H x) :
      N x ⊆ S := by
    intro y h
    obtain ⟨m,xy⟩ := mem_neighbors.mp h
    have yp : y ≠ p := fun e => lost (e ▸ xy.symm)
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨yp,m⟩,
      closed x y ax (mem_neighbors.mp m).2 ne yp xy hx⟩
  obtain ⟨z,az,pz,hz⟩ := yes
  obtain ⟨u,au,pu,hu⟩ := no
  obtain ⟨x,hx,hp⟩ := exists_mem_notMem_of_card_lt_card
    (show ({p} : Finset V).card < (N z).card by rw [card_singleton,sz az]; decide)
  have xp : x ≠ p := fun e => hp (mem_singleton.mpr e)
  obtain ⟨xl,zx⟩ := mem_neighbors.mp hx
  have ax := (mem_neighbors.mp xl).2
  have px := tf (mem_neighbors.mpr ⟨mem_univ _,az⟩) pm xl pz.symm zx
  have sx := sub ax xp px (closed z x az ax pz.ne.symm xp zx hz)
  have um : u ∈ N p := mem_neighbors.mpr ⟨mem_neighbors.mpr ⟨mem_univ _,au⟩,pu⟩
  obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card
    (show ((N p).erase u).card < (N x).card by
      rw [card_erase_of_mem um,sz pa.symm,sz ax]; decide)
  obtain ⟨yl,xy⟩ := mem_neighbors.mp hy
  obtain ⟨ey,hY⟩ := mem_filter.mp (sx hy)
  have py : ¬ F.Adj p y := fun e => ny (mem_erase.mpr
    ⟨fun eq => hu (eq ▸ hY),mem_neighbors.mpr ⟨yl,e⟩⟩)
  have ay := (mem_neighbors.mp yl).2
  have sy := sub ay (mem_erase.mp ey).1 py hY
  have dis : Disjoint (N x) (N y) := by
    apply disjoint_left.mpr
    intro w hw hw'
    obtain ⟨wl,xw⟩ := mem_neighbors.mp hw
    exact tf xl yl wl xy xw (mem_neighbors.mp hw').2
  have h := card_le_card (union_subset sx sy)
  rw [card_union_of_disjoint dis,sz ax,sz ay] at h
  exact h

theorem link_cross (core : Core G F) (hk : G.CliqueFree 4) (cub : Cubic F)
    (bd : Bounded G) (pa : F.Adj p a) (H : V → Prop)
    (yes : ∃ z, F.Adj a z ∧ F.Adj p z ∧ H z)
    (no : ∃ z, F.Adj a z ∧ F.Adj p z ∧ ¬ H z) :
    ∃ x y, F.Adj a x ∧ F.Adj a y ∧ x ≠ p ∧ y ≠ p ∧ F.Adj x y ∧ H x ∧ ¬ H y := by
  by_contra empty
  have big := link_side core hk cub pa H yes no (fun x y ax ay xp yp xy h =>
    Classical.byContradiction fun n => empty ⟨x,y,ax,ay,xp,yp,xy,h,n⟩)
  have big' := link_side core hk cub pa (fun i => ¬ H i) no
    (by simpa only [not_not] using yes)
    (fun x y ax ay xp yp xy h n => empty ⟨y,x,ay,ax,yp,xp,xy.symm,n,h⟩)
  let R := (neighborsIn F univ a).erase p
  have add {A B : Finset V} (i : 6 ≤ A.card) (j : 6 ≤ B.card) (ab : Disjoint A B)
      (asub : A ⊆ R) (bsub : B ⊆ R) : 12 ≤ R.card := by
    have u := card_le_card (union_subset asub bsub)
    rw [card_union_of_disjoint ab] at u
    omega
  have sides (P Q : V → Prop) (d : ∀ i, P i → Q i → False)
      (u : 6 ≤ (R.filter P).card) (v : 6 ≤ (R.filter Q).card) : 12 ≤ R.card :=
    add u v (disjoint_left.mpr fun i h k => d i (mem_filter.mp h).2 (mem_filter.mp k).2)
      (filter_subset _ _) (filter_subset _ _)
  have low := sides H (fun i => ¬ H i) (fun _ h k => k h) big big'
  unfold R at low
  rw [card_erase_of_mem (mem_neighbors.mpr ⟨mem_univ _,pa.symm⟩)] at low
  have n := core.link_size bd a
  omega

def face (x y z : V) : Finset (Sym2 V) := {s(x,y),s(x,z),s(y,z)}

omit [Fintype V] in
theorem face_flip (x y z : V) : face y x z = face x y z := by
  unfold face
  rw [@Sym2.eq_swap _ y x,Finset.pair_comm s(y,z) s(x,z)]

omit [Fintype V] in
theorem face_tail (x y z : V) : face x z y = face x y z := by
  unfold face
  rw [@Sym2.eq_swap _ z y,insert_comm s(x,z) s(x,y)]

def faces (F : SimpleGraph V) : Finset (Finset (Sym2 V)) :=
  univ.filter fun t => ∃ x y z, F.Adj x y ∧ F.Adj x z ∧ F.Adj y z ∧ t = face x y z

theorem face_in {z : V} (ab : F.Adj a b) (az : F.Adj a z) (bz : F.Adj b z) :
    face a b z ∈ faces F :=
  mem_filter.mpr ⟨mem_univ _,a,b,z,ab,az,bz,rfl⟩

theorem face_at {t : Finset (Sym2 V)} (ht : t ∈ faces F) (e : s(a,b) ∈ t) :
    F.Adj a b ∧ ∃ z, F.Adj a z ∧ F.Adj b z ∧ t = face a b z := by
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := (mem_filter.mp ht).2
  simp only [face,mem_insert,mem_singleton,Sym2.eq_iff] at e
  rcases e with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨xy,_,xz,yz,rfl⟩
  · exact ⟨xy.symm,_,yz,xz,face_flip _ _ _⟩
  · exact ⟨xz,_,xy,yz.symm,face_tail _ _ _⟩
  · exact ⟨xz.symm,_,yz.symm,xy,(face_tail _ _ _).trans (face_flip _ _ _)⟩
  · exact ⟨yz,_,xy.symm,xz.symm,(face_flip _ _ _).trans (face_tail _ _ _)⟩
  · exact ⟨yz.symm,_,xz.symm,xy.symm,
      (face_flip _ _ _).trans ((face_tail _ _ _).trans (face_flip _ _ _))⟩

theorem faces_bound (cub : Cubic F) (e : Sym2 V) :
    ((faces F).filter (e ∈ ·)).card ≤ 3 := by
  induction e using Sym2.ind with
  | _ x y =>
    by_cases h : F.Adj x y
    · let C := (univ : Finset V).filter fun z => F.Adj x z ∧ F.Adj y z
      have sub : (faces F).filter (s(x,y) ∈ ·) ⊆ C.image (face x y) := by
        intro t ht
        obtain ⟨m,f⟩ := mem_filter.mp ht
        obtain ⟨_,z,xz,yz,rfl⟩ := face_at m f
        exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,xz,yz⟩,rfl⟩
      exact (card_le_card sub).trans (card_image_le.trans (cub h).le)
    · have empty : (faces F).filter (s(x,y) ∈ ·) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro t ht
        exact h (face_at (mem_filter.mp ht).1 (mem_filter.mp ht).2).1
      simp [empty]

theorem face_size {t : Finset (Sym2 V)} (ht : t ∈ faces F) : t.card = 3 := by
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := (mem_filter.mp ht).2
  have := xy.ne
  have := xz.ne
  have := yz.ne
  have a : s(x,y) ≠ s(x,z) := by simp only [ne_eq,Sym2.eq_iff]; grind
  have b : s(x,y) ≠ s(y,z) := by simp only [ne_eq,Sym2.eq_iff]; grind
  have c : s(x,z) ≠ s(y,z) := by simp only [ne_eq,Sym2.eq_iff]; grind
  simp [face,a,b,c]

def Wheel.spokeset (w : Wheel F p) := w.rim.image (fun i => s(p,i))

def Wheel.openFaces (w : Wheel F p) :=
  (faces F).filter fun t => (t ∩ w.spokeset).card ≤ 1

omit [Fintype V] in
theorem Wheel.spoke (w : Wheel F p) (ha : a ∈ w.rim) : s(p,a) ∈ w.spokeset :=
  mem_image_of_mem _ ha

omit [Fintype V] in
theorem Wheel.outer (w : Wheel F p) (ap : a ≠ p) (bp : b ≠ p) :
    s(a,b) ∉ w.spokeset := by
  intro h
  obtain ⟨z,_,eq⟩ := mem_image.mp h
  exact (Sym2.eq_iff.mp eq).elim (fun e => ap e.1.symm) (fun e => bp e.1.symm)

theorem Wheel.blocked (w : Wheel F p) (ha : a ∈ w.rim) (hb : b ∈ w.rim) (ne : a ≠ b) :
    face p a b ∉ w.openFaces := by
  intro h
  have n := (mem_filter.mp h).2
  have sub : {s(p,a),s(p,b)} ⊆ face p a b ∩ w.spokeset :=
    insert_subset (mem_inter.mpr ⟨by simp [face],w.spoke ha⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨by simp [face],w.spoke hb⟩))
  have c := (card_le_card sub).trans n
  rw [card_pair_eq_two_iff.mpr (show s(p,a) ≠ s(p,b) by
    simp only [ne_eq,Sym2.eq_iff]; grind)] at c
  omega

theorem Wheel.one_open (w : Wheel F p) (cub : Cubic F) (ha : a ∈ w.rim) :
    (w.openFaces.filter (s(p,a) ∈ ·)).card ≤ 1 := by
  obtain ⟨b,hb,ab,ne⟩ := w.around a ha
  obtain ⟨hs,as',_⟩ := w.step a ha
  have pa := w.center a ha
  have t := face_in pa (w.center b hb) ab
  have u := face_in pa (w.center _ hs) as'
  have sub : insert (face p a b) (insert (face p a (w.succ a))
      (w.openFaces.filter (s(p,a) ∈ ·))) ⊆ (faces F).filter (s(p,a) ∈ ·) := by
    exact insert_subset (mem_filter.mpr ⟨t,by simp [face]⟩)
      (insert_subset (mem_filter.mpr ⟨u,by simp [face]⟩)
        (filter_subset_filter _ (filter_subset _ _)))
  have n := (card_le_card sub).trans (faces_bound cub _)
  have diff : face p a b ≠ face p a (w.succ a) := by
    intro eq
    have m : s(p,b) ∈ face p a (w.succ a) := eq ▸ (by simp [face] : s(p,b) ∈ face p a b)
    have := ab.ne
    have := pa.ne
    simp only [face,mem_insert,mem_singleton,Sym2.eq_iff] at m
    grind
  rw [card_insert_of_notMem (by
        intro h
        exact (mem_insert.mp h).elim diff (fun m => w.blocked ha hb ab.ne (mem_filter.mp m).1)),
    card_insert_of_notMem (fun h => w.blocked ha hs as'.ne (mem_filter.mp h).1)] at n
  omega

end Erdos151
