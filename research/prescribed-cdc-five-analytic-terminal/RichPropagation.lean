import FivePaletteSemantics
import ClosureBridge
import Mathlib.Tactic.Abel

namespace MarkedTreeCut.FivePalette
abbrev Nibble := Fin 4 → Bit
def coords (u v : Nibble) : Fin 4 → Color := fun i => (u i,v i)
def pvec (p : Fin 4 → Color) : Nibble := fun i => (p i).1
def vvec (p : Fin 4 → Color) : Nibble := fun i => (p i).2
def hRich (b : Branch (Fin 5)) : Prop :=
  ∃ v : Nibble, ∀ u, coords u v ∈ profile b
def vRich (b : Branch (Fin 5)) : Prop :=
  ∃ u : Nibble, ∀ v, coords u v ∈ profile b
def rich (b : Branch (Fin 5)) : Prop := hRich b ∨ vRich b

theorem profile_exists (b : Branch (Fin 5)) : ∃ c, c∈profile b := by
  have hA : sA≠0 := by decide
  have split : ∀ a : Color, a ≠ 0 → ∃ b d : Color, b ≠ 0 ∧ d ≠ 0 ∧ b+d=a := by decide
  obtain ⟨f,hf⟩ := MarkedTreeCut.profile_nonempty split b hA
  exact ⟨_,⟨f,hf,rfl⟩⟩

theorem plus_z2 (x : Bit) : x+x=0 := (by decide : ∀ x : Bit, x+x=0) x

theorem fork_coords (a b : Branch (Fin 5)) (u v p q : Nibble)
    (h : coords u v ∈ profile a) (k : coords p q ∈ profile b) :
    coords (v+(p+q)) (u+q) ∈ profile (.fork a b) := by
  apply (normalized_fork _ _ _).mpr
  exact ⟨_,h,_,k,.inl rfl⟩

theorem fork_coords_tau (a b : Branch (Fin 5)) (u v p q : Nibble)
    (h : coords u v ∈ profile a) (k : coords p q ∈ profile b) :
    coords (v+(p+q)) ((u+q)+(v+(p+q))) ∈ profile (.fork a b) := by
  apply (normalized_fork _ _ _).mpr
  exact ⟨_,h,_,k,.inr rfl⟩

theorem coords_parts (p : Fin 4 → Color) : coords (pvec p) (vvec p)=p := by
  funext i
  exact Prod.eta _

theorem rich_left (a b : Branch (Fin 5)) (h : rich a) : rich (.fork a b) := by
  obtain ⟨z,hz⟩ := profile_exists b
  rw [←coords_parts z] at hz
  let p := pvec z; let q := vvec z
  rcases h with ⟨v,hv⟩|⟨u,hu⟩
  · right
    refine ⟨v+(p+q),fun r => ?_⟩
    have h := fork_coords a b (r-q) v p q (hv (r-q)) hz
    simpa using h
  · left
    refine ⟨u+q,fun r => ?_⟩
    have h := fork_coords a b u (r-(p+q)) p q (hu (r-(p+q))) hz
    simpa using h

theorem rich_right (a b : Branch (Fin 5)) (h : rich b) : rich (.fork a b) := by
  obtain ⟨z,hz⟩ := profile_exists a
  rw [←coords_parts z] at hz
  let u := pvec z; let v := vvec z
  rcases h with ⟨q,hq⟩|⟨p,hp⟩
  · left
    refine ⟨u+q,fun r => ?_⟩
    have h := fork_coords a b u v ((r-v)-q) q hz (hq ((r-v)-q))
    rwa [sub_add_cancel,add_sub_cancel] at h
  · left
    refine ⟨u+v+p,fun r => ?_⟩
    let q := (r-v)-p
    have h := fork_coords_tau a b u v p q hz (hp q)
    have e : v+(p+q)=r := by
      dsimp [q]
      abel
    have h2 : (u+q)+(v+(p+q))=u+v+p := by
      funext i
      change u i+q i+(v i+(p i+q i))=u i+v i+p i
      rw [show u i+q i+(v i+(p i+q i))=(u i+v i+p i)+(q i+q i) by abel,plus_z2,add_zero]
    rwa [h2,e] at h

theorem fork_profile_comm (a b : Branch (Fin 5)) : profile (.fork a b)=profile (.fork b a) := by
  ext z
  constructor <;> rintro ⟨f,h,hf⟩ <;> exact ⟨f,branch_flow_comm h,hf⟩

theorem full_of_h_left (a b : Branch (Fin 5)) (ha : hRich a) (hb : rich b)
    (z : Fin 4 → Color) : z ∈ profile (.fork a b) := by
  rw [←coords_parts z]
  let t := pvec z; let s := vvec z
  obtain ⟨v,hv⟩ := ha
  rcases hb with ⟨q,hq⟩|⟨p,hp⟩
  · let p := t-v-q
    have h := fork_coords a b (s-q) v p q (hv (s-q)) (hq p)
    have e : v+(p+q)=t := by dsimp [p]; abel
    rwa [e,sub_add_cancel] at h
  · let q := t-v-p
    have h := fork_coords a b (s-q) v p q (hv (s-q)) (hp q)
    have e : v+(p+q)=t := by dsimp [q]; abel
    rwa [e,sub_add_cancel] at h

theorem two_rich_full (a b : Branch (Fin 5)) (ha : rich a) (hb : rich b)
     (z : Fin 4 → Color) : z ∈ profile (.fork a b) := by
  rcases ha with h|⟨u,hu⟩
  · exact full_of_h_left a b h hb z
  rcases hb with h|⟨p,hp⟩
  · rw [fork_profile_comm]
    exact full_of_h_left b a h (.inr ⟨u,hu⟩) z
  rw [←coords_parts z]
  let t := pvec z; let s := vvec z
  let q := s-u
  have h := fork_coords a b u (t-(p+q)) p q (hu (t-(p+q))) (hp q)
  have e : u+q=s := by dsimp [q]; abel
  rwa [e,sub_add_cancel] at h

theorem two_rich_against_any (a b z : Branch (Fin 5))
    (ha : rich a) (hb : rich b) : ZeroJoin (.fork a b) z Color := by
  obtain ⟨p,hp⟩ := profile_exists z
  have hz := (zero_join_iff_profile_intersection (.fork a b) z).mpr
    ⟨p,two_rich_full a b ha hb p,hp⟩
  exact ⟨sA,hz⟩

theorem no_inherited_thin (a b : Branch (Fin 5)) (h : ¬rich (.fork a b)) :
    (¬rich a) ∧ ¬rich b :=
  ⟨fun ha => h (rich_left a b ha), fun hb => h (rich_right a b hb)⟩

theorem inherited_against_rich (a b z : Branch (Fin 5))
    (o : Obstruction (.fork a b) z Color) (h : rich a ∨ rich b) : ¬rich z := by
  intro hz
  have z2 : ∀ a : Color, a+a=0 := by decide
  have os := obstruction_swap _ _ o
  rcases h with ha|hb
  · exact (obstruction_rotate₂ z2 _ _ _ os).2 ((zeroJoin_swap _ _).mpr (two_rich_against_any a z b ha hz))
  · exact (obstruction_rotate z2 _ _ _ os).2 ((zeroJoin_swap _ _).mpr (two_rich_against_any z b a hz hb))

theorem leaf_thin (m : Fin 5) : ¬rich (.leaf m) := by
  rintro (⟨v,h⟩|⟨u,h⟩)
  · have h0 := h 0
    have h1 := h 1
    rw [projected_leaf] at h0 h1
    have eq := (Set.mem_singleton_iff.mp h0).trans (Set.mem_singleton_iff.mp h1).symm
    have bad := congrArg (fun f : Fin 4 → Color => (f 0).1) eq
    exact (by decide : (0 : Bit) ≠ 1) bad
  · have h0 := h 0
    have h1 := h 1
    rw [projected_leaf] at h0 h1
    have eq := (Set.mem_singleton_iff.mp h0).trans (Set.mem_singleton_iff.mp h1).symm
    have bad := congrArg (fun f : Fin 4 → Color => (f 0).2) eq
    exact (by decide : (0 : Bit) ≠ 1) bad

#print axioms leaf_thin
#print axioms two_rich_full
#print axioms no_inherited_thin
#print axioms inherited_against_rich
#print axioms rich_left
#print axioms rich_right
end MarkedTreeCut.FivePalette
