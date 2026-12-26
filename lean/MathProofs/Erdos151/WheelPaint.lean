import MathProofs.Erdos151.WheelMatch

/-! Alternate the spoke colors, then color the matched edge of any
triangle reached by a colored edge. Minimality handles the rest. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {E V : Type*} [Fintype V] {F G : SimpleGraph V} {p : V}

def Both (S : Finset E) (c : E → Bool) (t : Finset E) : Prop :=
  ∃ x ∈ t, x ∈ S ∧ ∃ y ∈ t, y ∈ S ∧ c x ≠ c y

theorem Both.extend {S D t : Finset E} {c d : E → Bool}
    (h : Both S c t) (sub : S ⊆ D) (eq : ∀ e ∈ S, d e = c e) : Both D d t := by
  obtain ⟨x,xt,xs,y,yt,ys,n⟩ := h
  exact ⟨x,xt,sub xs,y,yt,sub ys,by rw [eq x xs,eq y ys]; exact n⟩

theorem grow_colors [Fintype E] [DecidableEq E] (B : Finset E) (c : E → Bool)
    (T : Finset (Finset E)) (f : T → E) (inj : Function.Injective f)
    (used : ∀ t, f t ∈ t.val \ B) :
    ∃ S : Finset E, ∃ d : E → Bool, B ⊆ S ∧ (∀ e ∈ B, d e = c e) ∧
      ∀ t ∈ T, ∀ e ∈ t, e ∈ S → Both S d t := by
  let P (S : Finset E) (d : E → Bool) := B ⊆ S ∧ (∀ e ∈ B, d e = c e) ∧
    ∀ t : T, f t ∈ S → Both S d t.val
  let A := univ.filter fun S => ∃ d, P S d
  have init : B ∈ A := mem_filter.mpr ⟨mem_univ _,c,Subset.refl _,fun _ _ => rfl,
    fun t h => ((mem_sdiff.mp (used t)).2 h).elim⟩
  obtain ⟨S,hs,maxi⟩ := exists_max_image A Finset.card ⟨_,init⟩
  obtain ⟨d,sub,old,ok⟩ := (mem_filter.mp hs).2
  refine ⟨S,d,sub,old,?_⟩
  intro t ht e et es
  let u : T := ⟨t,ht⟩
  by_cases done : f u ∈ S
  · exact ok u done
  let D := insert (f u) S
  let b := fun a => if a = f u then !(d e) else d a
  have same (a) (h : a ∈ S) : b a = d a :=
    ite_eq_right (show a ≠ f u from fun eq => done (eq ▸ h))
  have m : D ∈ A := by
    refine mem_filter.mpr ⟨mem_univ _,b,sub.trans (subset_insert _ _),
      fun a h => (same a (sub h)).trans (old a h),?_⟩
    intro v h
    rcases mem_insert.mp h with eq|ev
    · have vu := inj eq
      subst v
      refine ⟨e,et,mem_insert_of_mem es,f u,(mem_sdiff.mp (used u)).1,mem_insert_self _ _,?_⟩
      rw [same e es]
      simp [b]
    · exact (ok v ev).extend (subset_insert _ _) same
  have bad := maxi D m
  rw [show D.card = _ from card_insert_of_notMem done] at bad
  omega

theorem Wheel.alternate (w : Wheel F p) :
    ∃ c : Sym2 V → Bool, ∀ t ∈ faces F, t ∉ w.openFaces → Both w.spokeset c t := by
  let g := fun i => s(p,i)
  let _ : Nonempty V := ⟨p⟩
  have inj : Function.Injective g := by
    intro a b eq
    rcases Sym2.eq_iff.mp eq with h|⟨x,y⟩
    · exact h.2
    · exact y.trans x
  let c := fun e => w.col (Function.invFun g e)
  have val (a) : c s(p,a) = w.col a := congrArg w.col (Function.leftInverse_invFun inj a)
  refine ⟨c,?_⟩
  intro t ht n
  have count : 1 < (t ∩ w.spokeset).card :=
    lt_of_not_ge fun h => n (mem_filter.mpr ⟨ht,h⟩)
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp count
  obtain ⟨xt,xs⟩ := mem_inter.mp hx
  obtain ⟨yt,ys⟩ := mem_inter.mp hy
  refine ⟨x,xt,xs,y,yt,ys,?_⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp xs
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ys
  rw [val,val]
  obtain ⟨_,z,pz,az,rfl⟩ := face_at ht xt
  have ap := (w.center a ha).ne
  have ab : F.Adj a b := by
    simp only [face,mem_insert,mem_singleton] at yt
    rcases yt with h|h|h
    · exact (ne h.symm).elim
    · exact (show b = z from inj h).symm ▸ az
    · rcases Sym2.eq_iff.mp h with h|h
      · exact (ap h.1).elim
      · exact (pz.ne h.1).elim
  rcases w.induced a ha b hb ab with h|h
  · rw [← h]
    exact (w.step a ha).2.2
  · rw [← h]
    exact (w.step b hb).2.2.symm

def avoidEdges (F : SimpleGraph V) (S : Finset (Sym2 V)) : SimpleGraph V where
  Adj x y := F.Adj x y ∧ s(x,y) ∉ S
  symm := ⟨fun _ _ h => ⟨h.1.symm,by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def addColor (F A : SimpleGraph V) (S : Finset (Sym2 V)) (c : Sym2 V → Bool)
    (i : Bool) : SimpleGraph V where
  Adj x y := F.Adj x y ∧ (A.Adj x y ∨ (s(x,y) ∈ S ∧ c s(x,y) = i))
  symm := ⟨fun _ _ h => ⟨h.1.symm,by rw [Sym2.eq_swap]; exact h.2.imp_left SimpleGraph.Adj.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem addColor_free {A : SimpleGraph V} {S : Finset (Sym2 V)} {c : Sym2 V → Bool}
    (sub : A ≤ avoidEdges F S) (tf : TriangleFreeOn A univ)
    (ok : ∀ t ∈ faces F, ∀ e ∈ t, e ∈ S → Both S c t) (i : Bool) :
    TriangleFreeOn (addColor F A S c i) univ := by
  intro x y z hx hy hz xy xz yz
  have value {u v} (h : (addColor F A S c i).Adj u v) (s : s(u,v) ∈ S) :
      c s(u,v) = i := (h.2.resolve_left (fun a => (sub a).2 s)).2
  have mono (e) (h : e ∈ face x y z) (m : e ∈ S) : c e = i := by
    simp only [face,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact value xy m
    · exact value xz m
    · exact value yz m
  have off (e) (h : e ∈ face x y z) : e ∉ S := by
    intro m
    obtain ⟨a,at',as',b,bt,bs,n⟩ := ok _ (face_in xy.1 xz.1 yz.1) e h m
    exact n ((mono _ at' as').trans (mono _ bt bs).symm)
  exact tf hx hy hz (xy.2.resolve_right (fun h => off _ (by simp [face]) h.1))
    (xz.2.resolve_right (fun h => off _ (by simp [face]) h.1))
    (yz.2.resolve_right (fun h => off _ (by simp [face]) h.1))

/-- A cubic core cannot exist at any order under the host degree bound. -/
theorem Core.not_cubic (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G)
    (cub : Cubic F) : False := by
  obtain ⟨p,u,e⟩ := core.edge
  obtain ⟨w⟩ := has_wheel core hk bd cub e
  obtain ⟨f,inj,used⟩ := w.matching core hk cub bd
  obtain ⟨c,seed⟩ := w.alternate
  obtain ⟨S,d,sub,old,good⟩ := grow_colors w.spokeset c w.openFaces f inj used
  have ok (t) (ht : t ∈ faces F) (a) (ha : a ∈ t) (s : a ∈ S) : Both S d t := by
    by_cases h : t ∈ w.openFaces
    · exact good t h a ha s
    · exact (seed t ht h).extend sub old
  obtain ⟨a,ha⟩ := w.start
  obtain ⟨A,B,h⟩ := core.smaller (D := avoidEdges F S) (fun _ _ k => k.1)
    (w.center a ha) (fun k => k.2 (sub (w.spoke ha)))
  apply core.2.1
  refine ⟨addColor F A S d true,addColor F B S d false,fun _ _ k => k.1,fun _ _ k => k.1,
    addColor_free h.red h.redFree ok _,addColor_free h.blue h.blueFree ok _,?_,?_⟩
  · intro x y hx hy xy
    by_cases m : s(x,y) ∈ S
    · cases eq : d s(x,y)
      · exact .inr ⟨xy,.inr ⟨m,eq⟩⟩
      · exact .inl ⟨xy,.inr ⟨m,eq⟩⟩
    · exact (h.cover hx hy ⟨xy,m⟩).imp (fun i => ⟨xy,.inl i⟩) (fun i => ⟨xy,.inl i⟩)
  · intro x y hx hy r b
    rcases r.2 with i|⟨m,eq⟩ <;> rcases b.2 with j|⟨n,eq'⟩
    · exact h.disjoint hx hy i j
    · exact (h.red i).2 n
    · exact (h.blue j).2 m
    · exact Bool.noConfusion (eq.symm.trans eq')

theorem Core.high (core : Core G F) (hk : G.CliqueFree 4) (bd : Bounded G) :
    ∃ x y, F.Adj x y ∧ 4 ≤ codegree F x y := by
  by_contra! low
  exact core.not_cubic hk bd fun _ _ e =>
    cubic_of_cap core (fun a b h => by have := low a b h; omega) e

end Erdos151
