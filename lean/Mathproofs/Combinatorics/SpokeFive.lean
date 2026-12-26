import Mathlib.Combinatorics.Matroid.Rank.ENat
namespace SpokeRank
open Set
noncomputable def r (M : Matroid Nat) (A : Finset Nat) : Nat := (M.eRk (A : Set Nat)).toNat
theorem rFinite (M : Matroid Nat) (A : Finset Nat) : M.eRk (A : Set Nat) ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp : (↑A.card : ℕ∞) ≠ ⊤)
    (by simpa using M.eRk_le_encard (A : Set Nat))
theorem rCard (M : Matroid Nat) (A : Finset Nat) : r M A ≤ A.card := by
  apply ENat.toNat_le_of_le_natCast
  simpa using M.eRk_le_encard (A : Set Nat)
theorem rMono (M : Matroid Nat) {A B : Finset Nat} (h : A ⊆ B) : r M A ≤ r M B :=
  ENat.toNat_le_toNat (M.eRk_mono (by exact_mod_cast h)) (rFinite M B)
theorem rankJoin (M : Matroid Nat) (A B P : Finset Nat)
    (ha : P ⊆ A) (hb : P ⊆ B) : r M (A∪B) + r M P ≤ r M A + r M B := by
  have h := M.eRk_inter_add_eRk_union_le (A : Set Nat) (B : Set Nat)
  rw [← Finset.coe_inter, ← Finset.coe_union] at h
  have h' := ENat.toNat_le_toNat h (by
    rw [← ENat.natCast_toNat (rFinite M A), ← ENat.natCast_toNat (rFinite M B)]
    simp)
  rw [ENat.toNat_add (rFinite M (A∩B)) (rFinite M (A∪B)),
    ENat.toNat_add (rFinite M A) (rFinite M B)] at h'
  have hm := rMono M (Finset.subset_inter ha hb)
  unfold r at hm ⊢
  omega
theorem grow (M : Matroid Nat) {A H E P : Finset Nat}
    (hH : H ⊆ A) (hP : P ⊆ H) (hE : P ⊆ E) :
    r M (A∪E) + r M P ≤ r M A+r M E := rankJoin M A E P (hP.trans hH) hE
theorem stepBound (M : Matroid Nat) {A B : Finset Nat} (e : Nat)
    (he : e ∈ B) (hb : B.erase e ⊆ A)
    (hcycle : r M (B.erase e) = r M B) : r M (insert e A) ≤ r M A := by
  have h := rankJoin M A B (B.erase e) hb (Finset.erase_subset _ _)
  have hEq : A ∪ B = insert e A := by
    ext f
    by_cases hf : f = e
    · subst f
      simp [he]
    · simp only [Finset.mem_union, Finset.mem_insert, hf, false_or]
      exact ⟨fun H => H.elim id (fun hB => hb (Finset.mem_erase.mpr ⟨hf,hB⟩)), Or.inl⟩
  rw [hEq, hcycle] at h
  omega
theorem zeroRim (M : Matroid Nat) (a b c : Nat)
    (ha : r M {a} = 0) (hb : r M {b} = 0)
    (hc : r M {a,b,c} = r M {a,b}) : r M {c} = 0 := by
  have h := rankJoin M {a} {b} ∅ (by simp) (by simp)
  have hu : ({a} : Finset Nat) ∪ {b} = {a,b} := by ext v; simp
  rw [hu,ha,hb] at h
  have hm : r M {c} ≤ r M {a,b,c} := rMono M (by simp)
  omega
theorem pathBound (M : Matroid Nat) (a b c d e : Nat) :
    r M {a,b,c,d,e} + r M {b} + r M {c} + r M {d} ≤
    r M {a,b}+r M {b,c}+r M {c,d}+r M {d,e} := by
  have h0 := rankJoin M {a,b} {b,c} {b} (by simp) (by simp)
  have h1 := rankJoin M {a,b,c} {c,d} {c} (by simp) (by simp)
  have h2 := rankJoin M {a,b,c,d} {d,e} {d} (by simp) (by simp)
  have h01 : ({a,b} : Finset Nat) ∪ {b,c} = {a,b,c} := by ext v; simp
  have h12 : ({a,b,c} : Finset Nat) ∪ {c,d} = {a,b,c,d} := by ext v; simp
  have h23 : ({a,b,c,d} : Finset Nat) ∪ {d,e} = {a,b,c,d,e} := by ext v; simp
  rw [h01] at h0
  rw [h12] at h1
  rw [h23] at h2
  omega
#print axioms pathBound
#print axioms stepBound
#print axioms zeroRim
theorem fiveArithmetic (R S s0 s1 s2 s3 s4 p0 p1 p2 p3 p4 c0 c1 c2 c3 c4 : Nat)
    (total : R+p0+p1+p2+p3+p4 ≤ S+c0+c1+c2+c3+c4)
    (s0b : s0≤1) (s1b : s1≤1) (s2b : s2≤1) (s3b : s3≤1) (s4b : s4≤1)
    (_p0l : s0≤p0) (_p0r : s1≤p0) (_p1l : s1≤p1) (_p1r : s2≤p1)
    (_p2l : s2≤p2) (_p2r : s3≤p2) (_p3l : s3≤p3) (_p3r : s4≤p3)
    (_p4l : s4≤p4) (_p4r : s0≤p4)
    (c0b : c0≤14) (c1b : c1≤14) (c2b : c2≤14) (c3b : c3≤14) (c4b : c4≤14)
    (c0z : s0=0 → s1=0 → c0≤13) (c1z : s1=0 → s2=0 → c1≤13)
    (c2z : s2=0 → s3=0 → c2≤13) (c3z : s3=0 → s4=0 → c3≤13)
    (c4z : s4=0 → s0=0 → c4≤13)
    (path0 : S+s1+s2+s3 ≤ p0+p1+p2+p3)
    (path1 : S+s2+s3+s4 ≤ p1+p2+p3+p4)
    (path2 : S+s3+s4+s0 ≤ p2+p3+p4+p0)
    (path3 : S+s4+s0+s1 ≤ p3+p4+p0+p1)
    (path4 : S+s0+s1+s2 ≤ p4+p0+p1+p2) : R ≤ 67 := by
  by_cases z0 : s0=0 <;> by_cases z1 : s1=0 <;> by_cases z2 : s2=0 <;>
    by_cases z3 : s3=0 <;> by_cases z4 : s4=0 <;> simp_all <;> omega
#print axioms fiveArithmetic
end SpokeRank

namespace Reversal
abbrev Step := Nat × Nat
def Added (S : List Nat) (ops : List Step) : List Nat := ops.map Prod.fst ++ S
inductive Activate (T : Nat → List Nat) (S : List Nat) : List Step → Prop
  | nil : Activate T S []
  | snoc {P : List Step} {e t : Nat} : Activate T S P →
      e ∉ Added S P → e ∈ T t →
      (∀ f ∈ T t, f = e ∨ f ∈ Added S P) →
      Activate T S (P ++ [(e,t)])
def ReverseTrail (T : Nat → List Nat) (ban : Nat) : List Nat → Prop
  | [] => True
  | t::R => ∃ e, e ≠ ban ∧ e ∈ T t ∧
      (∀ u ∈ R, e ∉ T u) ∧ ReverseTrail T ban R
theorem usedMembers (T : Nat → List Nat) (S : List Nat)
    {P : List Step} (h : Activate T S P) :
    ∀ i ∈ P.map Prod.snd, ∀ x ∈ T i, x ∈ Added S P := by
  induction h with
  | nil => simp
  | @snoc P e t _ _ _ ht ih =>
    intro i hi x hx
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton] at hi
    simp only [Added, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append, List.mem_append, List.mem_cons]
    rcases hi with hi | rfl
    · have hz := ih i hi x hx
      simpa only [Added, List.mem_append, or_assoc] using
        (show x ∈ P.map Prod.fst ∨ x = e ∨ x ∈ S from by
          rcases List.mem_append.mp hz with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h))
    · rcases ht x hx with rfl | hz
      · simp
      · rcases List.mem_append.mp hz with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
theorem reverseSound (T : Nat → List Nat) (S : List Nat) (ban : Nat)
    {P : List Step} (h : Activate T S P) (hb : ∀ p ∈ P, p.1 ≠ ban) :
    ReverseTrail T ban (P.map Prod.snd).reverse := by
  induction h with
  | nil => trivial
  | @snoc P e t h hnew he _ ih =>
    have hban : e ≠ ban := hb (e,t) (by simp)
    have hb' : ∀ p ∈ P, p.1 ≠ ban := fun p hp => hb p (by simp [hp])
    simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      ReverseTrail]
    exact ⟨e,hban,he,fun u hu hm =>
      hnew (usedMembers T S h u (List.mem_reverse.mp hu) e hm), ih hb'⟩
theorem trianglesNodup (T : Nat → List Nat) (S : List Nat)
    {P : List Step} (h : Activate T S P) : (P.map Prod.snd).Nodup := by
  induction h with
  | nil => simp
  | @snoc P e t h hnew he _ ih =>
    have hv : t ∉ P.map Prod.snd := fun ht => hnew (usedMembers T S h t ht e he)
    rw [List.map_append, List.nodup_append]
    exact ⟨ih, by simp, fun a ha b hb hEq => by
      have hbt : b = t := by simpa only [List.map_cons, List.map_nil, List.mem_singleton] using hb
      exact hv ((hEq.trans hbt) ▸ ha)⟩
theorem edgesNodup (T : Nat → List Nat) (S : List Nat)
    {P : List Step} (h : Activate T S P) : (Added S P).Nodup ↔ S.Nodup := by
  induction h with
  | nil => simp [Added]
  | @snoc P e t h hn _ _ ih =>
    have h1 : e ∉ P.map Prod.fst := fun hm => hn (List.mem_append_left S hm)
    have h2 : e ∉ S := fun hm => hn (List.mem_append_right _ hm)
    rw [← ih]
    simp only [Added, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append, List.nodup_append, List.nodup_cons, List.mem_cons]
    constructor
    · rintro ⟨ha, ⟨_, hs⟩, hdis⟩
      exact ⟨ha, hs, fun a ha' b hb' => hdis a ha' b (Or.inr hb')⟩
    · rintro ⟨ha, hs, hdis⟩
      exact ⟨ha, ⟨h2,hs⟩, fun a ha' b hb' => by
        rcases hb' with rfl | hb'
        · exact fun h => h1 (h ▸ ha')
        · exact hdis a ha' b hb'⟩
#print axioms reverseSound
#print axioms trianglesNodup
#print axioms edgesNodup
theorem noSeedEdgeFired (T : Nat → List Nat) (S : List Nat)
    {P : List Step} (h : Activate T S P) : ∀ p ∈ P, p.1 ∉ S := by
  induction h with
  | nil => simp
  | @snoc P e t h hn _ _ ih =>
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ih p hp
    · have hpt : p = (e,t) := List.mem_singleton.mp hp
      subst p
      exact fun he => hn (List.mem_append_right _ he)
#print axioms noSeedEdgeFired
theorem firingEdgeMem (T : Nat → List Nat) (S : List Nat)
    {P : List Step} (h : Activate T S P) : ∀ p ∈ P, p.1 ∈ T p.2 := by
  induction h with
  | nil => simp
  | @snoc P e t _ _ he _ ih =>
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ih p hp
    · have hpt : p = (e,t) := List.mem_singleton.mp hp
      subst p
      exact he
end Reversal

namespace SpokeRank
open Reversal
theorem addedEq (S : List Nat) (P : List Step) (e t : Nat) (f : Nat → Nat) :
    ((Added S (P ++ [(e,t)])).map f).toFinset =
      insert (f e) ((Added S P).map f).toFinset := by
  ext x
  simp only [Added, List.map_append, List.map_cons, List.map_nil,
    List.append_assoc, List.singleton_append, Finset.mem_insert,
    List.mem_toFinset, List.mem_append, List.mem_cons]
  tauto
theorem rankAlong (M : Matroid Nat) (T : Nat → List Nat) (S : List Nat) (f : Nat → Nat)
    {P : List Step} (h : Activate T S P)
    (cycle : ∀ q ∈ P, r M (((T q.2).map f).toFinset.erase (f q.1)) =
      r M ((T q.2).map f).toFinset) :
    r M ((Added S P).map f).toFinset ≤ r M (S.map f).toFinset := by
  induction h with
  | nil => simp [Added]
  | @snoc P e t h _ he ht ih =>
    rw [addedEq]
    have hc := cycle (e,t) (by simp)
    have H := stepBound M (A := ((Added S P).map f).toFinset)
      (B := ((T t).map f).toFinset) (f e) (by simp; exact ⟨e,he,rfl⟩) ?_ hc
    · exact H.trans (ih fun q hq => cycle q (by simp [hq]))
    · intro x hx
      have hx' := Finset.mem_erase.mp hx
      obtain ⟨y,hy,hf⟩ := List.mem_map.mp (List.mem_toFinset.mp hx'.2)
      rcases ht y hy with hye | hya
      · subst y
        exact False.elim (hx'.1 hf.symm)
      · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hya,hf⟩)
#print axioms rankAlong
end SpokeRank

namespace Reversal
def PairedErase (T : Nat → List Nat) : List Step → Prop
  | [] => True
  | (e,t)::R => e ∈ T t ∧ (∀ p ∈ R, e ∉ T p.2) ∧ PairedErase T R
theorem pairedOfForward (T : Nat → List Nat) (S : List Nat)
    {P : List Step} (h : Activate T S P) : PairedErase T P.reverse := by
  induction h with
  | nil => trivial
  | @snoc P e t h hn he _ ih =>
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, PairedErase]
    exact ⟨he, (fun p hp hmem => hn
      (usedMembers T S h p.2 (List.mem_map.mpr ⟨p,List.mem_reverse.mp hp,rfl⟩) e hmem)), ih⟩
theorem PairedErase.restrict {T : Nat → List Nat} {R : List Step}
    (h : PairedErase T R) (pick : Step → Bool) :
    PairedErase T (R.filter pick) := by
  induction R with
  | nil => trivial
  | cons p R ih =>
    rcases p with ⟨e,t⟩
    obtain ⟨he,hf,hr⟩ := h
    simp only [List.filter_cons]
    split
    · exact ⟨he, fun p hp => hf p ((List.mem_filter.mp hp).1), ih hr⟩
    · exact ih hr
theorem PairedErase.relabel {T U : Nat → List Nat} {R : List Step}
    (h : PairedErase T R) (ef tf back : Nat → Nat)
    (faith : ∀ p ∈ R, (T p.2).map ef = U (tf p.2))
    (roundtrip : ∀ p ∈ R, ∀ e ∈ T p.2, back (ef e) = e) :
    PairedErase U (R.map fun p => (ef p.1,tf p.2)) := by
  induction R with
  | nil => trivial
  | cons p R ih =>
    rcases p with ⟨e,t⟩
    obtain ⟨he,hf,hr⟩ := h
    have head : (e,t) ∈ (e,t)::R := by simp
    simp only [List.map_cons, PairedErase]
    refine ⟨?_, ?_, ?_⟩
    · rw [← faith (e,t) head]
      exact List.mem_map.mpr ⟨e,he,rfl⟩
    · intro q hq hmem
      rcases List.mem_map.mp hq with ⟨p,hp,rfl⟩
      rw [← faith p (by simp [hp])] at hmem
      rcases List.mem_map.mp hmem with ⟨a,ha,hEq⟩
      have h1 := roundtrip (e,t) head e he
      have h2 := roundtrip p (by simp [hp]) a ha
      have hAE : a = e := h2.symm.trans ((congrArg back hEq).trans h1)
      exact hf p hp (hAE ▸ ha)
    · exact ih hr (fun p hp => faith p (by simp [hp]))
        (fun p hp => roundtrip p (by simp [hp]))
theorem PairedErase.toTrail {T : Nat → List Nat} {R : List Step} (h : PairedErase T R)
    (ban : Nat) (hb : ∀ p ∈ R, p.1 ≠ ban) :
    ReverseTrail T ban (R.map Prod.snd) := by
  induction R with
  | nil => trivial
  | cons p R ih =>
    rcases p with ⟨e,t⟩
    obtain ⟨he,hf,hr⟩ := h
    refine ⟨e,hb (e,t) (by simp),he,?_,ih hr (fun p hp => hb p (by simp [hp]))⟩
    intro u hu
    obtain ⟨p,hp,ht⟩ := List.mem_map.mp hu
    simpa only [← ht] using hf p hp
#print axioms pairedOfForward
#print axioms PairedErase.restrict
#print axioms PairedErase.relabel
#print axioms PairedErase.toTrail
end Reversal

set_option maxRecDepth 16000
set_option maxHeartbeats 0
namespace SlotProjection
open Reversal
def slots : List (List Nat) := [[5,6,95,7,100,8,96,104,97,101,106,102,109,103,105,107,113,108,110,114,0,42,43,44,9,111,118,45,10,115,46,1,53,54,40,55,56,98,112,116,57,11,99,117,119,120,121],[12,13,122,14,127,15,123,131,124,128,133,129,136,130,132,134,140,135,137,141,1,58,59,60,16,138,145,61,17,142,62,2,64,65,52,66,67,125,139,143,68,18,126,144,146,147,148],[19,20,149,21,154,22,150,158,151,155,160,156,163,157,159,161,167,162,164,168,2,69,70,71,23,165,172,72,24,169,73,3,75,76,63,77,78,152,166,170,79,25,153,171,173,174,175],[26,27,176,28,181,29,177,185,178,182,187,183,190,184,186,188,194,189,191,195,3,80,81,82,30,192,199,83,31,196,84,4,85,86,74,87,88,179,193,197,89,32,180,198,200,201,202],[33,34,203,35,208,36,204,212,205,209,214,210,217,211,213,215,221,216,218,222,4,90,91,92,37,219,226,93,38,223,94,0,47,48,41,49,50,206,220,224,51,39,207,225,227,228,229]]
def base : List (List Nat) := [[0,1,2],[0,5,6],[0,41,42],[1,3,4],[3,5,7],[20,24,27],[20,28,30],[20,31,34],[24,31,35],[24,41,45],[28,31,36],[2,8,9],[6,8,10],[8,37,38],[37,42,46],[4,13,14],[9,11,12],[11,13,16],[7,14,15],[10,17,18],[15,17,19],[12,21,22],[18,25,26],[21,25,27],[21,32,34],[25,32,35],[32,38,40],[16,22,23],[19,43,44],[23,29,30],[23,33,34],[29,33,36],[33,39,40],[39,43,46],[26,44,45],[27,34,35],[30,34,36]]
def loc (t : Nat) : List Nat := base.toArray[t]!
def es (i : Nat) : List Nat := slots.getD i []
def decodeE (i e : Nat) : Nat := (es i).idxOf e
def encodeE (i e : Nat) : Nat := (es i).getD e 230
def T (t : Nat) : List Nat := (loc (t%37)).map (encodeE (t/37))
def kept (i : Nat) (R : List Step) := R.filter fun p => p.2/37 == i
def mapped (i : Nat) (R : List Step) := (kept i R).map fun p => (decodeE i p.1,p.2%37)
def blockOK (t : Nat) : Bool :=
  (((T t).map (decodeE (t/37))) == loc (t%37)) &&
  (T t).all (fun e => encodeE (t/37) (decodeE (t/37) e) == e)
theorem blockCert : (List.range 185).all blockOK = true := by decide
theorem localPaired (R : List Step) (i : Nat)
    (h : PairedErase T R) (hval : ∀ p ∈ R, p.2 < 185) :
    PairedErase loc (mapped i R) := by
  apply (h.restrict (fun p => p.2/37 == i)).relabel (decodeE i) (· % 37) (encodeE i)
  · intro p hp
    have hs := List.mem_filter.mp hp
    have hi : p.2/37 = i := by simpa using hs.2
    have ha := List.all_eq_true.mp blockCert p.2 (List.mem_range.mpr (hval p hs.1))
    simp only [blockOK, Bool.and_eq_true, beq_iff_eq] at ha
    simpa only [hi] using ha.1
  · intro p hp e he
    have hs := List.mem_filter.mp hp
    have hi : p.2/37 = i := by simpa using hs.2
    have ha := List.all_eq_true.mp blockCert p.2 (List.mem_range.mpr (hval p hs.1))
    simp only [blockOK, Bool.and_eq_true, beq_iff_eq] at ha
    have hv := List.all_eq_true.mp ha.2 e he
    simpa [hi] using hv
theorem splitFive (R : List Step) (hval : ∀ p ∈ R, p.2 < 185) :
    R.length = (kept 0 R).length+(kept 1 R).length+(kept 2 R).length+
      (kept 3 R).length+(kept 4 R).length := by
  induction R with
  | nil => rfl
  | cons p R ih =>
    have hv := hval p (by simp)
    have hR := ih (fun q hq => hval q (by simp [hq]))
    have hi : p.2/37 = 0 ∨ p.2/37 = 1 ∨ p.2/37 = 2 ∨ p.2/37 = 3 ∨ p.2/37 = 4 := by omega
    rcases hi with h | h | h | h | h <;> simp [kept, h] at hR ⊢ <;> omega
#print axioms blockCert
#print axioms localPaired
#print axioms splitFive
theorem mapNodupBy {α : Type} (L : List α) (f g : α → Nat)
    (hn : (L.map f).Nodup)
    (hi : ∀ a ∈ L, ∀ b ∈ L, g a = g b → f a = f b) : (L.map g).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hh := List.nodup_cons.mp hn
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      rcases List.mem_map.mp hm with ⟨b,hb,he⟩
      exact hh.1 (List.mem_map.mpr ⟨b,hb,hi b (by simp [hb]) a (by simp) he⟩)
    · exact ih hh.2 (fun a ha b hb => hi a (by simp [ha]) b (by simp [hb]))
theorem localNodup (R : List Step) (i : Nat) (h : (R.map Prod.snd).Nodup) :
    ((mapped i R).map Prod.snd).Nodup := by
  change (((kept i R).map fun p => (decodeE i p.1,p.2%37)).map Prod.snd).Nodup
  rw [List.map_map]
  apply mapNodupBy (kept i R) Prod.snd
  · exact (List.filter_sublist.map _).nodup h
  · intro a ha b hb he
    have hA : a.2/37 = i := by simpa using (List.mem_filter.mp ha).2
    have hB : b.2/37 = i := by simpa using (List.mem_filter.mp hb).2
    change a.2%37=b.2%37 at he
    omega
theorem pairedMems {U : Nat → List Nat} (R : List Step) (h : PairedErase U R) :
    ∀ q ∈ R, q.1 ∈ U q.2 := by
  induction R with
  | nil => simp
  | cons p R ih =>
    rcases p with ⟨e,t⟩
    obtain ⟨he,_,hr⟩ := h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact he
    · exact ih hr q hq
theorem localCaps
    (erasure : ∀ D R : List Nat, (∀ i < 37, i ∈ D ∨ i ∈ R) →
      (D.length ≤ 3 → ¬ ReverseTrail loc 47 R) ∧
      (D.length ≤ 4 → ¬ ReverseTrail loc 20 R) ∧ (D.length ≤ 4 → ¬ ReverseTrail loc 31 R))
    (R : List Step) (h : PairedErase loc R)
    (hn : (R.map Prod.snd).Nodup) (hv : ∀ p ∈ R, p.2 < 37) :
    R.length ≤ 33 ∧
    ((∀ p ∈ R, p.1 ≠ 20) → R.length ≤ 32) ∧
    ((∀ p ∈ R, p.1 ≠ 31) → R.length ≤ 32) := by
  let Q := R.map Prod.snd
  let D := (List.range 37).filter fun i => !(Q.contains i)
  have hc : ∀ i < 37, i ∈ D ∨ i ∈ Q := by
    intro i hi
    by_cases hm : i ∈ Q
    · exact Or.inr hm
    · exact Or.inl (List.mem_filter.mpr ⟨List.mem_range.mpr hi,by simpa using hm⟩)
  have hd : (D ++ Q).Nodup := List.nodup_append.mpr
    ⟨List.filter_sublist.nodup List.nodup_range,hn,fun a ha b hb e => by
      subst b
      have hnot := (List.mem_filter.mp ha).2
      simp [hb] at hnot⟩
  have hb : D.length + R.length ≤ 37 := by
    have hle := hd.length_le_of_subset (l₂ := List.range 37) (by
      intro j hj
      rcases List.mem_append.mp hj with hD | hQ
      · exact (List.mem_filter.mp hD).1
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hQ
        exact List.mem_range.mpr (hv p hp))
    simpa [Q] using hle
  have banValid : ∀ p ∈ R, p.1 ≠ 47 := by
    intro p hp
    have h47 : (List.range 37).all (fun i => !(loc i).contains 47) = true := by decide
    have hz := List.all_eq_true.mp h47 p.2 (List.mem_range.mpr (hv p hp))
    have hm := pairedMems R h p hp
    intro he
    have hn : 47 ∉ loc p.2 := by simpa using hz
    exact hn (he ▸ hm)
  have hbnd := erasure D Q hc
  refine ⟨?_, fun he => ?_, fun he => ?_⟩
  · by_cases hh : D.length ≤ 3
    · exact False.elim (hbnd.1 hh (h.toTrail 47 banValid))
    · omega
  · by_cases hh : D.length ≤ 4
    · exact False.elim (hbnd.2.1 hh (h.toTrail 20 he))
    · omega
  · by_cases hh : D.length ≤ 4
    · exact False.elim (hbnd.2.2 hh (h.toTrail 31 he))
    · omega
#print axioms localNodup
#print axioms localCaps
abbrev BoundInput := ∀ D R : List Nat, (∀ i < 37, i ∈ D ∨ i ∈ R) →
    (D.length ≤ 3 → ¬ ReverseTrail loc 47 R) ∧
    (D.length ≤ 4 → ¬ ReverseTrail loc 20 R) ∧ (D.length ≤ 4 → ¬ ReverseTrail loc 31 R)
theorem keptCaps (baseBound : BoundInput) (R : List Step) (i : Nat)
    (h : PairedErase T R) (hn : (R.map Prod.snd).Nodup)
    (hv : ∀ p ∈ R, p.2 < 185) :
    (kept i R).length ≤ 33 ∧
    ((∀ p ∈ mapped i R, p.1 ≠ 20) → (kept i R).length ≤ 32) ∧
    ((∀ p ∈ mapped i R, p.1 ≠ 31) → (kept i R).length ≤ 32) := by
  have hh := localCaps baseBound (mapped i R) (localPaired R i h hv) (localNodup R i hn) (by
    intro p hp
    rcases List.mem_map.mp hp with ⟨q,hq,rfl⟩
    exact Nat.mod_lt _ (by decide))
  simpa [mapped] using hh
theorem globalLocalEdge (R : List Step) (i spoke : Nat)
    (h : PairedErase T R) (hv : ∀ p ∈ R, p.2 < 185)
    (hex : ∃ p ∈ mapped i R, p.1 = spoke) :
    ∃ q ∈ R, q.2/37 = i ∧ q.1 = encodeE i spoke := by
  rcases hex with ⟨p,hp,he⟩
  rcases List.mem_map.mp hp with ⟨q,hq,rfl⟩
  have hh := List.mem_filter.mp hq
  have hi : q.2/37 = i := by simpa using hh.2
  have hqE : q.1 ∈ T q.2 := pairedMems R h q hh.1
  have hc := List.all_eq_true.mp blockCert q.2 (List.mem_range.mpr (hv q hh.1))
  simp only [blockOK,Bool.and_eq_true,beq_iff_eq] at hc
  have hz : encodeE i (decodeE i q.1) = q.1 := by
    simpa [hi] using List.all_eq_true.mp hc.2 q.1 hqE
  exact ⟨q,hh.1,hi, hz.symm.trans (congrArg (encodeE i) he)⟩
theorem sameMapMem {α : Type} (L : List α) (f : α → Nat)
    (hn : (L.map f).Nodup) (x y : α) (hx : x ∈ L) (hy : y ∈ L)
    (he : f x = f y) : x = y := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    have ha := List.nodup_cons.mp hn
    by_cases hxa : x = a
    · by_cases hya : y = a
      · exact hxa.trans hya.symm
      · have hy' : y ∈ L := (List.mem_cons.mp hy).resolve_left hya
        have hfy : f y = f a := he.symm.trans (congrArg f hxa)
        exact False.elim (ha.1 (List.mem_map.mpr ⟨y,hy',hfy⟩))
    · have hx' : x ∈ L := (List.mem_cons.mp hx).resolve_left hxa
      by_cases hya : y = a
      · exact False.elim (ha.1 (List.mem_map.mpr ⟨x,hx',he.trans (congrArg f hya)⟩))
      · have hy' : y ∈ L := (List.mem_cons.mp hy).resolve_left hya
        exact ih ha.2 hx' hy'
theorem adjacentCaps (baseBound : BoundInput) (R : List Step) (i j : Nat)
    (h : PairedErase T R) (nt : (R.map Prod.snd).Nodup) (ne : (R.map Prod.fst).Nodup)
    (hv : ∀ p ∈ R, p.2 < 185) (hd : i ≠ j)
    (hs : encodeE i 31 = encodeE j 20) :
    (kept i R).length ≤ 32 ∨ (kept j R).length ≤ 32 := by
  classical
  by_cases hi : (kept i R).length ≤ 32
  · exact Or.inl hi
  by_cases hj : (kept j R).length ≤ 32
  · exact Or.inr hj
  apply False.elim
  have oi : ∃ p ∈ mapped i R, p.1 = 31 := by
    apply Classical.byContradiction
    intro H
    apply hi
    exact (keptCaps baseBound R i h nt hv).2.2 (fun p hp he => H ⟨p,hp,he⟩)
  have oj : ∃ p ∈ mapped j R, p.1 = 20 := by
    apply Classical.byContradiction
    intro H
    apply hj
    exact (keptCaps baseBound R j h nt hv).2.1 (fun p hp he => H ⟨p,hp,he⟩)
  rcases globalLocalEdge R i 31 h hv oi with ⟨p,hp,hip,hep⟩
  rcases globalLocalEdge R j 20 h hv oj with ⟨q,hq,hjq,heq⟩
  have H := sameMapMem R Prod.fst ne p q hp hq (hep.trans (hs.trans heq.symm))
  subst q
  exact hd (hip.symm.trans hjq)
theorem cycleCap (b : BoundInput) (R : List Step)
    (h : PairedErase T R) (nt : (R.map Prod.snd).Nodup) (ne : (R.map Prod.fst).Nodup)
    (hv : ∀ p ∈ R, p.2 < 185) : R.length ≤ 162 := by
  have A := splitFive R hv
  have h0 := (keptCaps b R 0 h nt hv).1
  have h1 := (keptCaps b R 1 h nt hv).1
  have h2 := (keptCaps b R 2 h nt hv).1
  have h3 := (keptCaps b R 3 h nt hv).1
  have h4 := (keptCaps b R 4 h nt hv).1
  have h01 := adjacentCaps b R 0 1 h nt ne hv (by decide) (by decide)
  have h12 := adjacentCaps b R 1 2 h nt ne hv (by decide) (by decide)
  have h23 := adjacentCaps b R 2 3 h nt ne hv (by decide) (by decide)
  have h34 := adjacentCaps b R 3 4 h nt ne hv (by decide) (by decide)
  have h40 := adjacentCaps b R 4 0 h nt ne hv (by decide) (by decide)
  omega
#print axioms cycleCap
end SlotProjection

set_option maxRecDepth 9000
set_option maxHeartbeats 0
namespace DunceCover
def edgeCount : Nat := 47
def triangles : Array (List Nat) := #[[0,1,2],[0,5,6],[0,41,42],[1,3,4],[3,5,7],[20,24,27],[20,28,30],[20,31,34],[24,31,35],[24,41,45],[28,31,36],[2,8,9],[6,8,10],[8,37,38],[37,42,46],[4,13,14],[9,11,12],[11,13,16],[7,14,15],[10,17,18],[15,17,19],[12,21,22],[18,25,26],[21,25,27],[21,32,34],[25,32,35],[32,38,40],[16,22,23],[19,43,44],[23,29,30],[23,33,34],[29,33,36],[33,39,40],[39,43,46],[26,44,45],[27,34,35],[30,34,36]]
def cores0 : List (List Nat) := [[29,30,31,36],[23,24,25,35],[6,7,10,36],[5,7,8,35],[5,6,8,10,35,36],[5,7,8,23,24,25],[6,7,10,29,30,31],[5,6,8,10,23,24,25,36],[5,6,8,10,29,30,31,35],[5,6,8,10,23,24,25,29,30,31]]
def coresE : List (List Nat) := [[29,30,31,36],[23,24,25,35],[6,7,10,36],[5,7,8,35],[5,6,8,10,35,36],[5,7,8,23,24,25],[6,7,10,29,30,31],[5,6,8,10,23,24,25,36],[5,6,8,10,29,30,31,35],[5,6,8,10,23,24,25,29,30,31],[0,1,2,3,4,5,9,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27,28,30,32,33,34],[0,1,2,3,4,7,8,9,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,30,32,33,34],[0,1,2,3,4,5,9,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,30,32,33,34,35],[0,1,2,3,4,5,9,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,30,32,33,34,35],[0,1,2,3,4,7,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,30,32,33,34,35],[0,1,2,3,4,5,7,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,30,32,33,34],[0,1,2,3,4,7,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27,28,30,32,33,34,35],[0,1,2,3,4,5,9,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27,28,29,31,32,33,34,36],[0,1,2,3,4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,30,32,33,34,36],[0,1,2,3,4,7,8,9,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,29,31,32,33,34,36],[0,1,2,3,4,5,9,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,29,31,32,33,34,35,36],[0,1,2,3,4,5,9,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34,35,36],[0,1,2,3,4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,30,32,33,34,35,36],[0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,30,32,33,34,36],[0,1,2,3,4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27,28,30,32,33,34,35,36],[0,1,2,3,4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,29,31,32,33,34,36],[0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,29,31,32,33,34],[0,1,2,3,4,7,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34,35,36],[0,1,2,3,4,5,7,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34,36],[0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34],[0,1,2,3,4,7,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27,28,29,31,32,33,34,35,36],[0,1,2,3,4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27,28,29,31,32,33,34,35],[0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27,28,29,31,32,33,34],[0,1,2,3,4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,29,30,31,32,33,34],[0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,29,31,32,33,34,35],[0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,29,31,32,33,34,35],[0,1,2,3,4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34,35,36],[0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34,35],[0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34,35],[0,1,2,3,4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35]]
def coresF : List (List Nat) := [[29,30,31,36],[23,24,25,35],[6,7,10,36],[5,7,8,35],[5,6,8,10,35,36],[5,7,8,23,24,25],[6,7,10,29,30,31],[5,6,8,10,23,24,25,36],[5,6,8,10,29,30,31,35],[5,6,8,10,23,24,25,29,30,31],[0,1,2,3,4,8,9,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,30,32,33,34],[0,1,2,3,4,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,30,32,33,34,35],[0,1,2,3,4,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27,28,30,32,33,34,35],[0,1,2,3,4,5,7,9,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27,28,30,32,33,34],[0,1,2,3,4,5,7,9,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,30,32,33,34,35],[0,1,2,3,4,5,7,9,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,30,32,33,34,35],[0,1,2,3,4,5,7,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,30,32,33,34],[0,1,2,3,4,8,9,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,29,31,32,33,34,36],[0,1,2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27,28,30,32,33,34,36],[0,1,2,3,4,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34,35,36],[0,1,2,3,4,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27,28,29,31,32,33,34,35,36],[0,1,2,3,4,5,7,9,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27,28,29,31,32,33,34,36],[0,1,2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,30,32,33,34,35,36],[0,1,2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,30,32,33,34,35,36],[0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,30,32,33,34,36],[0,1,2,3,4,5,7,9,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,29,31,32,33,34,35,36],[0,1,2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,29,31,32,33,34,35],[0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,29,31,32,33,34],[0,1,2,3,4,5,7,9,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34,35,36],[0,1,2,3,4,5,7,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34,36],[0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34],[0,1,2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27,28,29,31,32,33,34,36],[0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27,28,29,31,32,33,34],[0,1,2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27,28,29,30,31,32,33,34],[0,1,2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34,35,36],[0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34,35],[0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,31,32,33,34,35],[0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27,28,29,31,32,33,34,35],[0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27,28,29,31,32,33,34,35],[0,1,2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,35]]
def hits (D : List Nat) (C : List Nat) : Prop := ∃ i ∈ D, i ∈ C
def noHit : Nat → List (List Nat) → Bool
  | _, [] => false
  | 0, _ :: _ => true
  | k+1, C :: Cs => C.all fun i => noHit k (Cs.filter fun Z => !(Z.contains i))
theorem noHit_sound (k : Nat) (Cs : List (List Nat)) (D : List Nat) :
    noHit k Cs = true → D.length ≤ k → ¬ (∀ C ∈ Cs, hits D C) := by
  induction k generalizing Cs D with
  | zero =>
    cases Cs with
    | nil => simp [noHit]
    | cons C Cs =>
      intro _ h H
      have hd : D = [] := List.eq_nil_of_length_eq_zero (by omega)
      rcases H C (by simp) with ⟨i, hi, _⟩
      simp [hd] at hi
  | succ k ih =>
    cases Cs with
    | nil => simp [noHit]
    | cons C Cs =>
      intro h hd H
      rcases H C (by simp) with ⟨i, hD, hC⟩
      have hstep := (List.all_eq_true.mp h) i hC
      refine ih _ (D.erase i) hstep ?_ ?_
      · rw [List.length_erase_of_mem hD]
        omega
      · intro Z hZ
        have hz := List.mem_filter.mp hZ
        rcases H Z (by simp [hz.1]) with ⟨j, hj, hjZ⟩
        have hn : j ≠ i := by
          intro hji
          subst j
          simpa [hjZ] using hz.2
        exact ⟨j, (List.mem_erase_of_ne hn).2 hj, hjZ⟩
def validCore (ban : Nat) (C : List Nat) : Bool :=
  !C.isEmpty && C.all (· < triangles.size) &&
  (List.range edgeCount).all (fun j => j == ban ||
    (C.filter fun i => triangles[i]!.contains j).length != 1)
theorem certificates :
    cores0.all (validCore 47) = true ∧ noHit 3 cores0 = true ∧
    coresE.all (validCore 20) = true ∧ noHit 4 coresE = true ∧
    coresF.all (validCore 31) = true ∧ noHit 4 coresF = true := by
  decide
theorem boundedOmissionCannotHit :
    (∀ D, D.length ≤ 3 → ¬ (∀ C ∈ cores0, hits D C)) ∧
    (∀ D, D.length ≤ 4 → ¬ (∀ C ∈ coresE, hits D C)) ∧
    (∀ D, D.length ≤ 4 → ¬ (∀ C ∈ coresF, hits D C)) :=
  ⟨fun D h => noHit_sound 3 _ D certificates.2.1 h,
   fun D h => noHit_sound 4 _ D certificates.2.2.2.1 h,
   fun D h => noHit_sound 4 _ D certificates.2.2.2.2.2 h⟩
#print axioms certificates
#print axioms boundedOmissionCannotHit
def hostEdges : List (Nat × Nat) := [(0,1),(0,2),(1,2),(0,3),(2,3),(0,4),(1,4),(3,4),(1,5),(2,5),(4,5),(2,6),(5,6),(2,7),(3,7),(4,7),(6,7),(4,8),(5,8),(7,8),(0,9),(5,9),(6,9),(7,9),(0,10),(5,10),(8,10),(9,10),(0,11),(7,11),(9,11),(0,12),(5,12),(7,12),(9,12),(10,12),(11,12),(1,13),(5,13),(7,13),(12,13),(0,14),(1,14),(7,14),(8,14),(10,14),(13,14)]
def generatedTriangles : List (List Nat) :=
  (List.range 15).flatMap fun a =>
    (List.range 15).flatMap fun b =>
      (List.range 15).filterMap fun c =>
         if a < b ∧ b < c ∧ (a,b) ∈ hostEdges ∧ (a,c) ∈ hostEdges ∧ (b,c) ∈ hostEdges then
           some [hostEdges.idxOf (a,b), hostEdges.idxOf (a,c), hostEdges.idxOf (b,c)]
         else none
theorem triangleTable : generatedTriangles = triangles.toList := by decide
def trail : Nat → List Nat → Prop
  | _, [] => True
  | ban, t :: R => ∃ e, e ≠ ban ∧ e ∈ triangles[t]! ∧
      (∀ u ∈ R, e ∉ triangles[u]!) ∧ trail ban R
def adjacentCore (ban : Nat) (C : List Nat) : Bool :=
  C.all fun t => triangles[t]!.all fun e =>
    e == ban || C.any (fun u => u != t && triangles[u]!.contains e)
theorem noTrailContainingCore (ban : Nat) (C R : List Nat)
    (hne : C ≠ []) (hC : adjacentCore ban C = true)
    (hsub : ∀ t ∈ C, t ∈ R) : ¬ trail ban R := by
  induction R with
  | nil => cases C with
    | nil => exact False.elim (hne rfl)
    | cons c cs => exact False.elim (by simpa using hsub c (by simp))
  | cons t R ih =>
    intro h
    rcases h with ⟨e, he, heT, hf, hr⟩
    by_cases ht : t ∈ C
    · have hz := List.all_eq_true.mp (List.all_eq_true.mp hC t ht) e heT
      have hsome : C.any (fun u => u != t && triangles[u]!.contains e) = true := by
        simpa [he] using hz
      rcases List.any_eq_true.mp hsome with ⟨u, hu, hus⟩
      have hux : u ≠ t ∧ e ∈ triangles[u]! := by simpa using hus
      have hm := hsub u hu
      exact hf u (by simpa [hux.1] using hm) hux.2
    · apply ih _ hr
      intro u hu
      have hn : u ≠ t := fun h => ht (h ▸ hu)
      simpa [hn] using hsub u hu
theorem stableCertificates :
    cores0.all (fun C => !C.isEmpty && C.all (· < triangles.size) && adjacentCore 47 C) = true ∧
    coresE.all (fun C => !C.isEmpty && C.all (· < triangles.size) && adjacentCore 20 C) = true ∧
    coresF.all (fun C => !C.isEmpty && C.all (· < triangles.size) && adjacentCore 31 C) = true := by decide
theorem noCoveredTrail (K ban : Nat) (Cs : List (List Nat)) (D R : List Nat)
    (hsize : D.length ≤ K)
    (hno : noHit K Cs = true)
    (hcores : Cs.all (fun C => !C.isEmpty && C.all (· < triangles.size) && adjacentCore ban C) = true)
    (hcover : ∀ i < triangles.size, i ∈ D ∨ i ∈ R) : ¬ trail ban R := by
  classical
  have nh := noHit_sound K Cs D hno hsize
  have hx : ∃ C ∈ Cs, ¬ hits D C := by
    apply Classical.byContradiction
    intro h
    apply nh
    intro C hC
    apply Classical.byContradiction
    intro hhit
    exact h ⟨C,hC,hhit⟩
  rcases hx with ⟨C, hC, hd⟩
  have hc := List.all_eq_true.mp hcores C hC
  have hc' : C ≠ [] ∧ (∀ x ∈ C, x < triangles.size) ∧ adjacentCore ban C = true := by
    simpa [Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff, and_assoc] using
      (show (!C.isEmpty && (C.all fun x => decide (x < triangles.size)) && adjacentCore ban C) = true from hc)
  apply noTrailContainingCore ban C R hc'.1 hc'.2.2
  intro i hi
  rcases hcover i (hc'.2.1 i hi) with hin | hir
  · exact False.elim (hd ⟨i,hin,hi⟩)
  · exact hir
theorem eraseLowerBounds (D R : List Nat)
    (hcover : ∀ i < triangles.size, i ∈ D ∨ i ∈ R) :
    (D.length ≤ 3 → ¬ trail 47 R) ∧
    (D.length ≤ 4 → ¬ trail 20 R) ∧ (D.length ≤ 4 → ¬ trail 31 R) :=
  ⟨fun h => noCoveredTrail 3 47 cores0 D R h certificates.2.1 stableCertificates.1 hcover,
   fun h => noCoveredTrail 4 20 coresE D R h certificates.2.2.2.1 stableCertificates.2.1 hcover,
   fun h => noCoveredTrail 4 31 coresF D R h certificates.2.2.2.2.2 stableCertificates.2.2 hcover⟩
#print axioms triangleTable
#print axioms eraseLowerBounds
def seed : List Nat := [3,2,4,13,7,21,22,19,23,26,34,36,40,46]
def forward : List Nat → List (Nat × Nat × Nat) → Bool
  | A, [] => (List.range edgeCount).all A.contains
  | A, (e,a,b) :: R =>
    !(A.contains e) && A.contains a && A.contains b &&
    triangles.toList.any (fun T => T.contains e && T.contains a && T.contains b) &&
    forward (e :: A) R
theorem seed14 : seed.length = 14 ∧ 34 ∈ seed ∧ forward seed [(1,3,4),(0,1,2),(5,3,7),(6,0,5),(14,4,13),(15,7,14),(17,15,19),(12,21,22),(32,21,34),(38,32,40),(16,22,23),(11,13,16),(9,11,12),(8,2,9),(10,6,8),(37,8,38),(42,37,46),(41,0,42),(18,10,17),(25,18,26),(27,21,25),(35,25,32),(33,23,34),(29,33,36),(30,23,29),(39,33,40),(43,39,46),(44,19,43),(45,26,44),(24,41,45),(20,24,27),(28,20,30),(31,20,34)] = true := by decide
#print axioms seed14
def bothSeed : List Nat := [13,14,17,20,22,31,36,38,40,41,42,43,44,45,46]
theorem bothSeed15 : bothSeed.length = 15 ∧ 20 ∈ bothSeed ∧ 31 ∈ bothSeed ∧ forward bothSeed [(39,43,46),(37,42,46),(24,41,45),(35,24,31),(34,20,31),(33,39,40),(32,38,40),(30,34,36),(29,33,36),(28,31,36),(27,34,35),(26,44,45),(25,32,35),(23,33,34),(21,32,34),(19,43,44),(18,25,26),(16,22,23),(15,17,19),(12,21,22),(11,13,16),(10,17,18),(9,11,12),(8,37,38),(7,14,15),(6,8,10),(0,41,42),(5,0,6),(4,13,14),(3,5,7),(2,8,9),(1,3,4)] = true := by decide
#print axioms bothSeed15
end DunceCover

namespace DunceCover
def T : Nat → List Nat := fun i => triangles[i]!
theorem trailConvert (ban : Nat) (R : List Nat) :
    Reversal.ReverseTrail T ban R → trail ban R := by
  induction R with
  | nil => intro _; trivial
  | cons t ts ih =>
    intro h
    rcases h with ⟨e,he,ht,hfree,h⟩
    exact ⟨e,he,ht,hfree,ih h⟩
theorem actualBaseLower (S : List Nat) (P : List Reversal.Step)
    (h : Reversal.Activate T S P)
    (hvalid : ∀ p ∈ P, p.2 < triangles.size)
    (hfull : List.range edgeCount ⊆ Reversal.Added S P) :
    14 ≤ S.length ∧ (20 ∈ S → 15 ≤ S.length) ∧ (31 ∈ S → 15 ≤ S.length) := by
  let R := (P.map Prod.snd).reverse
  let D := (List.range triangles.size).filter fun i => !(R.contains i)
  have cover : ∀ i < triangles.size, i ∈ D ∨ i ∈ R := by
    intro i hi
    by_cases hR : i ∈ R
    · exact Or.inr hR
    · exact Or.inl (List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simpa using hR⟩)
  have hnR := Reversal.trianglesNodup T S h
  have hnD : D.Nodup := List.Nodup.sublist (List.filter_sublist) List.nodup_range
  have hd : (D ++ P.map Prod.snd).Nodup := List.nodup_append.mpr ⟨hnD,hnR, fun a ha b hb he => by
    subst b
    have hnot := (List.mem_filter.mp ha).2
    have hbase : a ∈ R := List.mem_reverse.mpr hb
    simp [hbase] at hnot⟩
  have hx : D.length + P.length ≤ 37 := by
    have hh := List.Nodup.length_le_of_subset hd (l₂ := List.range triangles.size) (by
      intro i hi
      rcases List.mem_append.mp hi with hD | hR
      · exact (List.mem_filter.mp hD).1
      · have hmap : i ∈ P.map Prod.snd := hR
        rcases List.mem_map.mp hmap with ⟨p,hp,rfl⟩
        exact List.mem_range.mpr (hvalid p hp))
    simpa [triangles] using hh
  have hp : 47 ≤ P.length + S.length := by
    simpa [edgeCount, Reversal.Added] using List.Nodup.length_le_of_subset List.nodup_range hfull
  have o := eraseLowerBounds D R cover
  have validBan (e : Nat) (he : e ∈ S) : trail e R := by
    apply trailConvert
    apply Reversal.reverseSound T S e h
    intro p hm hp
    exact Reversal.noSeedEdgeFired T S h p hm (hp.symm ▸ he)
  refine ⟨?_, ?_, ?_⟩
  · have h47 : trail 47 R := by
      apply trailConvert
      apply Reversal.reverseSound T S 47 h
      intro p hm hp
      -- A firing edge lies in its triangle, whose labels are below 47.
      have hv := hvalid p hm
      have hw : (List.range 37).all (fun i => (T i).all fun e => e < 47) = true := by decide
      have he := Reversal.firingEdgeMem T S h p hm
      have hv' : p.2 ∈ List.range 37 := List.mem_range.mpr (by simpa [triangles] using hv)
      have hlt : p.1 < 47 := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hw p.2 hv') p.1 he)
      omega
    by_cases hb : D.length ≤ 3
    · exact False.elim (o.1 hb h47)
    · omega
  · intro he
    by_cases hb : D.length ≤ 4
    · exact False.elim (o.2.1 hb (validBan 20 he))
    · omega
  · intro he
    by_cases hb : D.length ≤ 4
    · exact False.elim (o.2.2 hb (validBan 31 he))
    · omega
#print axioms actualBaseLower
end DunceCover

namespace DunceCover
def ordinaryWitness : List Reversal.Step := (((((((((((((((((((((((((((((((((([] : List Reversal.Step) ++ [(1, 3)]) ++ [(0, 0)]) ++ [(5, 4)]) ++ [(6, 1)]) ++ [(14, 15)]) ++ [(15, 18)]) ++ [(17, 20)]) ++ [(12, 21)]) ++ [(32, 24)]) ++ [(38, 26)]) ++ [(16, 27)]) ++ [(11, 17)]) ++ [(9, 16)]) ++ [(8, 11)]) ++ [(10, 12)]) ++ [(37, 13)]) ++ [(42, 14)]) ++ [(41, 2)]) ++ [(18, 19)]) ++ [(25, 22)]) ++ [(27, 23)]) ++ [(35, 25)]) ++ [(33, 30)]) ++ [(29, 31)]) ++ [(30, 29)]) ++ [(39, 32)]) ++ [(43, 33)]) ++ [(44, 28)]) ++ [(45, 34)]) ++ [(24, 9)]) ++ [(20, 5)]) ++ [(28, 6)]) ++ [(31, 7)])
theorem ordinaryActive : Reversal.Activate T seed ordinaryWitness := by
  unfold ordinaryWitness
  repeat' apply Reversal.Activate.snoc
  exact Reversal.Activate.nil
  all_goals decide
theorem ordinaryCovers : List.range edgeCount ⊆ Reversal.Added seed ordinaryWitness := by
  have hc : (List.range edgeCount).all (Reversal.Added seed ordinaryWitness).contains = true := by decide
  intro i hi
  simpa using List.all_eq_true.mp hc i hi
#print axioms ordinaryActive
#print axioms ordinaryCovers

def bothWitness : List Reversal.Step := ((((((((((((((((((((((((((((((((([] : List Reversal.Step) ++ [(39, 33)]) ++ [(37, 14)]) ++ [(24, 9)]) ++ [(35, 8)]) ++ [(34, 7)]) ++ [(33, 32)]) ++ [(32, 26)]) ++ [(30, 36)]) ++ [(29, 31)]) ++ [(28, 10)]) ++ [(27, 35)]) ++ [(26, 34)]) ++ [(25, 25)]) ++ [(23, 30)]) ++ [(21, 24)]) ++ [(19, 28)]) ++ [(18, 22)]) ++ [(16, 27)]) ++ [(15, 20)]) ++ [(12, 21)]) ++ [(11, 17)]) ++ [(10, 19)]) ++ [(9, 16)]) ++ [(8, 13)]) ++ [(7, 18)]) ++ [(6, 12)]) ++ [(0, 2)]) ++ [(5, 1)]) ++ [(4, 15)]) ++ [(3, 4)]) ++ [(2, 11)]) ++ [(1, 3)])
theorem bothActive : Reversal.Activate T bothSeed bothWitness := by
  unfold bothWitness
  repeat' apply Reversal.Activate.snoc
  exact Reversal.Activate.nil
  all_goals decide
theorem bothCovers : List.range edgeCount ⊆ Reversal.Added bothSeed bothWitness := by
  have hc : (List.range edgeCount).all (Reversal.Added bothSeed bothWitness).contains = true := by decide
  intro i hi
  simpa using List.all_eq_true.mp hc i hi
#print axioms bothActive
#print axioms bothCovers
end DunceCover

set_option maxRecDepth 15000
set_option maxHeartbeats 0
namespace SpokeFive
def edges : List Nat := [1,2,3,4,5,6,7,8,9,14,15,17,18,19,20,21,26,27,29,30,31,32,33,38,39,41,42,43,44,45,50,51,53,54,55,56,57,62,63,65,68,71,76,77,78,80,81,124,126,128,129,130,135,142,144,146,147,148,154,155,156,158,159,202,220,222,224,225,226,232,233,234,236,237,269,298,300,302,303,304,310,311,312,314,315,376,378,380,381,382,388,389,390,392,393,403,405,406,412,413,470,472,473,474,537,540,604,606,607,671,673,674,676,738,805,807,808,809,872,875,941,1073,1207,1209,1210,1216,1217,1274,1276,1277,1278,1341,1344,1408,1410,1411,1475,1477,1478,1480,1542,1609,1611,1612,1613,1676,1679,1745,1877,2011,2013,2014,2020,2021,2078,2080,2081,2082,2145,2148,2212,2214,2215,2279,2281,2282,2284,2346,2413,2415,2416,2417,2480,2483,2549,2681,2815,2817,2818,2824,2825,2882,2884,2885,2886,2949,2952,3016,3018,3019,3083,3085,3086,3088,3150,3217,3219,3220,3221,3284,3287,3353,3485,3619,3621,3622,3628,3629,3686,3688,3689,3690,3753,3756,3820,3822,3823,3887,3889,3890,3892,3954,4021,4023,4024,4025,4088,4091,4157,4289]
def adj : Array Nat := #[51011216090521846782,33722954009750330405,230806539,945383538709,3872290974466089,15860903831412932627,198273,7489,4737,13633,92870,5250,240518,153088,140295,4103,136260,94273,812122113,30670849,19398657,55836673,380370956,21495812,985137164,627048448,574619661,16777229,558104584,386138113,3326452170753,125627793409,79456894977,228707008513,1557999386648,88046829576,4035121774616,2568390443008,2353642078233,68719476761,2285996343312,1581621706753,13625148091400193,514571441799169,325455441821697,936783906865153,6381565487611952,360639813910544,16527858788728880,10520127254560768,9640517952340017,281474976710705,9363441022140448,6478322510856193,55808606582375186433,2107684625609392129,1333065489701666817,3837066882519662593,26138892237258358818,1477180677777522720,67698109598633295906,43090441234680905728,39487561532784508963,1152921504606847011,38352654426687143938,26535209004466962433]
def adjacent (u v : Nat) : Bool := adj[u]!.testBit v
def generatedEdges : List Nat :=
  (List.range 66).flatMap fun u => ((List.range 66).filter fun v => u < v && adjacent u v).map fun v => 66*u+v
def generatedTriangleCodes : List (List Nat) :=
  (List.range 66).flatMap fun u =>
    let ns := (List.range 66).filter fun v => u < v && adjacent u v
    ns.flatMap fun v =>
      (ns.filter fun w => v < w && adjacent v w).map fun w => [66*u+v,66*u+w,66*v+w]
def triangleIds : List (List Nat) := [[0,1,40],[0,4,41],[0,9,45],[0,10,46],[0,37,49],[0,38,50],[1,2,52],[1,9,55],[1,10,56],[1,16,61],[1,17,62],[2,3,63],[2,16,66],[2,17,67],[2,23,72],[2,24,73],[3,4,74],[3,23,77],[3,24,78],[3,30,83],[3,31,84],[4,30,87],[4,31,88],[4,37,93],[4,38,94],[5,6,95],[5,8,96],[5,11,99],[6,7,100],[7,8,104],[9,11,120],[12,13,122],[12,15,123],[12,18,126],[13,14,127],[14,15,131],[16,18,147],[19,20,149],[19,22,150],[19,25,153],[20,21,154],[21,22,158],[23,25,174],[26,27,176],[26,29,177],[26,32,180],[27,28,181],[28,29,185],[30,32,201],[33,34,203],[33,36,204],[33,39,207],[34,35,208],[35,36,212],[37,39,228],[40,42,53],[40,44,54],[40,45,55],[40,46,56],[41,47,90],[41,48,92],[41,49,93],[41,50,94],[42,43,109],[42,45,111],[43,44,113],[44,46,115],[47,49,219],[47,51,220],[48,50,223],[48,51,224],[52,58,64],[52,60,65],[52,61,66],[52,62,67],[53,55,111],[53,57,112],[54,56,115],[54,57,116],[58,59,136],[58,61,138],[59,60,140],[60,62,142],[63,69,75],[63,71,76],[63,72,77],[63,73,78],[64,66,138],[64,68,139],[65,67,142],[65,68,143],[69,70,163],[69,72,165],[70,71,167],[71,73,169],[74,80,85],[74,82,86],[74,83,87],[74,84,88],[75,77,165],[75,79,166],[76,78,169],[76,79,170],[80,81,190],[80,83,192],[81,82,194],[82,84,196],[85,87,192],[85,89,193],[86,88,196],[86,89,197],[90,91,217],[90,93,219],[91,92,221],[92,94,223],[95,97,101],[96,97,106],[97,98,112],[98,99,121],[100,103,105],[101,102,109],[102,103,113],[104,105,107],[106,108,110],[107,108,114],[110,111,118],[114,117,119],[116,117,121],[118,119,120],[122,124,128],[123,124,133],[124,125,139],[125,126,148],[127,130,132],[128,129,136],[129,130,140],[131,132,134],[133,135,137],[134,135,141],[137,138,145],[141,144,146],[143,144,148],[145,146,147],[149,151,155],[150,151,160],[151,152,166],[152,153,175],[154,157,159],[155,156,163],[156,157,167],[158,159,161],[160,162,164],[161,162,168],[164,165,172],[168,171,173],[170,171,175],[172,173,174],[176,178,182],[177,178,187],[178,179,193],[179,180,202],[181,184,186],[182,183,190],[183,184,194],[185,186,188],[187,189,191],[188,189,195],[191,192,199],[195,198,200],[197,198,202],[199,200,201],[203,205,209],[204,205,214],[205,206,220],[206,207,229],[208,211,213],[209,210,217],[210,211,221],[212,213,215],[214,216,218],[215,216,222],[218,219,226],[222,225,227],[224,225,229],[226,227,228]]
def triangles : Array (List Nat) := triangleIds.toArray
def initial : List Nat := [4,7,18,21,32,39,40,42,43,44,50,51,56,57,59,63,67,68,69,70,71,78,79,81,88,89,91,95,100,103,104,114,118,121,126,130,132,135,139,144,146,147,148,149,154,157,158,168,172,175,180,184,186,189,193,198,200,201,202,207,211,213,216,220,225,227,228,229]
def operations : List (Nat × Nat) := [(6,28),(5,25),(8,29),(96,26),(105,119),(107,122),(108,124),(109,63),(53,55),(112,76),(113,65),(102,121),(101,120),(97,115),(106,116),(98,117),(99,118),(11,27),(110,123),(111,125),(45,64),(55,75),(54,56),(115,77),(46,66),(116,78),(117,127),(119,126),(120,128),(9,30),(0,2),(10,3),(1,0),(20,40),(19,37),(22,41),(150,38),(159,147),(161,150),(162,152),(163,91),(75,83),(166,100),(167,93),(156,149),(155,148),(151,143),(160,144),(152,145),(153,146),(25,39),(164,151),(165,153),(72,92),(77,99),(76,84),(169,101),(73,94),(170,102),(171,155),(173,154),(174,156),(23,42),(2,14),(24,15),(3,11),(143,141),(125,132),(16,36),(66,12),(52,6),(65,90),(64,88),(62,74),(142,89),(17,13),(61,73),(145,142),(138,87),(60,72),(58,71),(141,140),(137,139),(140,81),(134,138),(136,79),(129,135),(133,137),(128,134),(124,131),(131,136),(123,130),(12,33),(15,32),(127,133),(14,35),(122,129),(13,34),(197,169),(179,160),(30,48),(87,21),(74,16),(86,110),(85,108),(84,98),(196,109),(31,22),(83,97),(199,170),(192,107),(82,96),(80,95),(195,168),(191,167),(194,105),(188,166),(190,103),(183,163),(187,165),(182,162),(178,159),(185,164),(177,158),(26,45),(29,44),(181,161),(28,47),(176,157),(27,46),(224,183),(206,174),(37,54),(49,4),(41,1),(48,70),(47,68),(94,62),(223,69),(38,5),(93,61),(226,184),(219,67),(92,60),(90,59),(222,182),(218,181),(221,113),(215,180),(217,111),(210,177),(214,179),(209,176),(205,173),(212,178),(204,172),(33,51),(36,50),(208,175),(35,53),(203,171),(34,52)]
def check : List Nat → List (Nat × Nat) → Bool
  | S, [] => (List.range 230).all S.contains
  | S, (e,t)::R => !(S.contains e) && triangles[t]!.contains e &&
      (triangles[t]!.all fun f => f == e || S.contains f) && check (e::S) R
def fullTrace : List Nat → List (Nat × Nat) → Prop
  | S, [] => ∀ i < 230, i ∈ S
  | S, (e,t)::R => e ∉ S ∧ e ∈ triangles[t]! ∧
      (∀ f ∈ triangles[t]!, f = e ∨ f ∈ S) ∧ fullTrace (e::S) R
theorem traceSound (S : List Nat) (R : List (Nat × Nat)) :
    check S R = true → fullTrace S R := by
  induction R generalizing S with
  | nil => intro h i hi; simpa using List.all_eq_true.mp h i (List.mem_range.mpr hi)
  | cons p R ih =>
    rcases p with ⟨e,t⟩
    intro h
    simp only [check, Bool.and_eq_true] at h
    refine ⟨by simpa using h.1.1.1, by simpa using h.1.1.2, ?_, ih _ h.2⟩
    intro f hf
    simpa using List.all_eq_true.mp h.1.2 f hf
theorem tableCounts :
    edges.length = 230 ∧ triangles.size = 185 ∧ initial.length = 68 ∧
    operations.length = 162 ∧ initial.Nodup := by decide
theorem explicitHost : generatedEdges = edges := by decide
theorem exactTriangles :
    generatedTriangleCodes = triangleIds.map (List.map (edges.getD · 0)) := by decide
theorem upper68 : initial.length = 68 ∧ fullTrace initial operations :=
  ⟨tableCounts.2.2.1, traceSound _ _ (by decide)⟩
#print axioms tableCounts
#print axioms explicitHost
#print axioms exactTriangles
#print axioms upper68
def baseEdges : List (Nat × Nat) := [(0,1),(0,2),(1,2),(0,3),(2,3),(0,4),(1,4),(3,4),(1,5),(2,5),(4,5),(2,6),(5,6),(2,7),(3,7),(4,7),(6,7),(4,8),(5,8),(7,8),(0,9),(5,9),(6,9),(7,9),(0,10),(5,10),(8,10),(9,10),(0,11),(7,11),(9,11),(0,12),(5,12),(7,12),(9,12),(10,12),(11,12),(1,13),(5,13),(7,13),(12,13),(0,14),(1,14),(7,14),(8,14),(10,14),(13,14)]
def baseTriangles : List (List Nat) := [[0,1,2],[0,5,6],[0,41,42],[1,3,4],[3,5,7],[20,24,27],[20,28,30],[20,31,34],[24,31,35],[24,41,45],[28,31,36],[2,8,9],[6,8,10],[8,37,38],[37,42,46],[4,13,14],[9,11,12],[11,13,16],[7,14,15],[10,17,18],[15,17,19],[12,21,22],[18,25,26],[21,25,27],[21,32,34],[25,32,35],[32,38,40],[16,22,23],[19,43,44],[23,29,30],[23,33,34],[29,33,36],[33,39,40],[39,43,46],[26,44,45],[27,34,35],[30,34,36]]
def embeddings : List (List Nat) := [[0,6,7,8,9,10,11,12,13,1,14,15,2,16,17],[0,18,19,20,21,22,23,24,25,2,26,27,3,28,29],[0,30,31,32,33,34,35,36,37,3,38,39,4,40,41],[0,42,43,44,45,46,47,48,49,4,50,51,5,52,53],[0,54,55,56,57,58,59,60,61,5,62,63,1,64,65]]
def em (g : List Nat) (e : Nat × Nat) : Nat :=
  let a := g.getD e.1 0
  let b := g.getD e.2 0
  66*min a b+max a b
def copiedEdgeLists : List (List Nat) := embeddings.map (fun g => baseEdges.map (em g))
def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a::R => if x ≤ a then x::a::R else a::ins x R
def uniqIns (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a::R => if x = a then a::R else if x < a then x::a::R else a::uniqIns x R
def sortN (xs : List Nat) : List Nat := xs.foldr ins []
def copiedEdgeSet : List Nat := copiedEdgeLists.flatten.foldr uniqIns []
def encodeTriangle (es : List Nat) : Nat :=
  (sortN es).foldl (fun a b => a*4356+b) 0
def copiedTriangleCodes : List Nat :=
  sortN (copiedEdgeLists.flatMap fun G => baseTriangles.map fun T =>
    encodeTriangle (T.map (G.getD · 0)))
def globalTriangleCodes : List Nat :=
  sortN (generatedTriangleCodes.map encodeTriangle)
theorem gluedTables : copiedEdgeSet = edges ∧ copiedTriangleCodes = globalTriangleCodes := by decide
theorem sharedEdges : 
    (List.range 5).all (fun i => (List.range 5).all fun j =>
      if i < j then
        (sortN ((copiedEdgeLists.getD i []).filter (copiedEdgeLists.getD j []).contains) ==
          (if j = i+1 then [j+1] else if i=0 ∧ j=4 then [1] else []))
      else true) = true := by decide
theorem omissionArithmetic (a b c d e : Nat)
    (ha : 4 ≤ a) (hb : 4 ≤ b) (hc : 4 ≤ c) (hd : 4 ≤ d) (he : 4 ≤ e)
    (hab : 5 ≤ a ∨ 5 ≤ b) (hbc : 5 ≤ b ∨ 5 ≤ c)
    (hcd : 5 ≤ c ∨ 5 ≤ d) (hde : 5 ≤ d ∨ 5 ≤ e)
    (hea : 5 ≤ e ∨ 5 ≤ a) : 23 ≤ a+b+c+d+e := by omega
#print axioms omissionArithmetic
#print axioms gluedTables
#print axioms sharedEdges
def insTriple (x : List Nat) : List (List Nat) → List (List Nat)
  | [] => [x]
  | a::R => if x.lex a then x::a::R else a::insTriple x R
def copyTriples : List (List Nat) :=
  (copiedEdgeLists.flatMap fun G => baseTriangles.map fun T =>
    sortN (T.map (G.getD · 0))).foldr insTriple []
def hostTriples : List (List Nat) :=
  (generatedTriangleCodes.map sortN).foldr insTriple []
theorem gluedTriangleLists : copyTriples = hostTriples := by decide
#print axioms gluedTriangleLists
end SpokeFive

namespace SlotProjection
open Reversal
theorem baseCertificate : BoundInput := by
  intro D R h
  have hb := DunceCover.eraseLowerBounds D R (by simpa [DunceCover.triangles] using h)
  have castTrail (ban : Nat) (L : List Nat) : ReverseTrail loc ban L → DunceCover.trail ban L := by
    induction L with
    | nil => intro _; trivial
    | cons t ts ih =>
      intro ht
      rcases ht with ⟨e,he,hm,hf,hR⟩
      exact ⟨e,he,hm,hf,ih hR⟩
  exact ⟨fun hk ht => hb.1 hk (castTrail 47 R ht),
    fun hk ht => hb.2.1 hk (castTrail 20 R ht),
    fun hk ht => hb.2.2 hk (castTrail 31 R ht)⟩
theorem groupedTableMatches :
   (((List.range 185).map (fun i => SpokeFive.sortN (T i))).foldr SpokeFive.insTriple []) =
   ((SpokeFive.triangleIds.map SpokeFive.sortN).foldr SpokeFive.insTriple []) := by decide
theorem actualLower68 (S : List Nat) (P : List Step) (hs : S.Nodup)
    (ha : Activate T S P) (hv : ∀ p ∈ P, p.2 < 185)
    (full : List.range 230 ⊆ Added S P) : 68 ≤ S.length := by
  have nt : (P.reverse.map Prod.snd).Nodup := by
    rw [List.map_reverse]
    exact (List.reverse_perm _).nodup_iff.mpr (trianglesNodup T S ha)
  have ne : (P.reverse.map Prod.fst).Nodup := by
    rw [List.map_reverse]
    have H := (edgesNodup T S ha).2 hs
    exact (List.reverse_perm _).nodup_iff.mpr (List.nodup_append.mp H).1
  have hr := cycleCap baseCertificate P.reverse (pairedOfForward T S ha) nt ne
    (fun p hp => hv p (List.mem_reverse.mp hp))
  have hh : 230 ≤ P.length + S.length := by
    simpa [Added] using List.Nodup.length_le_of_subset List.nodup_range full
  simp only [List.length_reverse] at hr
  omega
#print axioms baseCertificate
#print axioms groupedTableMatches
#print axioms actualLower68
end SlotProjection

namespace SpokeRank
open Reversal
open SlotProjection
abbrev HostCycles (M : Matroid Nat) := ∀ t < 185, ∀ e ∈ SlotProjection.T t,
    r M ((SlotProjection.T t).toFinset.erase e) = r M (SlotProjection.T t).toFinset
def E (i : Nat) := (es i).toFinset
def seedImage (i : Nat) := (DunceCover.seed.map (encodeE i)).toFinset
theorem ordinaryTriValid : (DunceCover.ordinaryWitness.all fun p => p.2 < 37) = true := by decide
theorem copiesCovered : (List.range 5).all (fun i =>
    (es i).all (((Added DunceCover.seed DunceCover.ordinaryWitness).map (encodeE i)).contains)) = true := by decide
theorem baseRank (M : Matroid Nat) (hcy : HostCycles M) (i : Nat) (hi : i < 5) :
    r M (E i) ≤ r M (seedImage i) := by
  have hh := rankAlong M DunceCover.T DunceCover.seed (encodeE i) DunceCover.ordinaryActive (by
    intro q hq
    have ht : q.2 < 37 := of_decide_eq_true (List.all_eq_true.mp ordinaryTriValid q hq)
    have hTi : SlotProjection.T (37*i+q.2) = (DunceCover.T q.2).map (encodeE i) := by
      have hd : (37*i+q.2)/37=i := by omega
      have hm : (37*i+q.2)%37=q.2 := by omega
      simp only [SlotProjection.T, hd, hm]
      rfl
    have he := Reversal.firingEdgeMem DunceCover.T DunceCover.seed DunceCover.ordinaryActive q hq
    have hcl := hcy (37*i+q.2) (by omega) (encodeE i q.1)
      (by rw [hTi]; exact List.mem_map.mpr ⟨q.1,he,rfl⟩)
    simpa only [hTi] using hcl)
  apply (rMono M ?_).trans hh
  intro e he
  have hcell := List.all_eq_true.mp copiesCovered i (List.mem_range.mpr hi)
  have hm : e ∈ es i := List.mem_toFinset.mp he
  exact List.mem_toFinset.mpr (by simpa using List.all_eq_true.mp hcell e hm)
theorem eachRank14 (M : Matroid Nat) (hcy : HostCycles M) (i : Nat) (hi : i < 5) :
    r M (E i) ≤ 14 := by
  have hh := baseRank M hcy i hi
  have hcard : (seedImage i).card ≤ 14 := by
    have h := List.toFinset_card_le (DunceCover.seed.map (encodeE i))
    simpa only [seedImage, List.length_map, DunceCover.seed14.1] using h
  exact hh.trans ((rCard M _).trans hcard)
theorem presentRim (i : Nat) : encodeE i 34 ∈ seedImage i := by
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨34,DunceCover.seed14.2.1,rfl⟩)
theorem zeroRimCopy (M : Matroid Nat) (hcy : HostCycles M) (i : Nat) (hi : i < 5)
    (ha : r M {encodeE i 20} = 0) (hb : r M {encodeE i 31} = 0) :
    r M {encodeE i 34} = 0 := by
  let a := encodeE i 20
  let b := encodeE i 31
  let c := encodeE i 34
  have hd : (37*i+7)/37=i := by omega
  have hm : (37*i+7)%37=7 := by omega
  have hT : SlotProjection.T (37*i+7) = [a,b,c] := by
    simp only [SlotProjection.T, hd, hm]
    rfl
  have hh := hcy (37*i+7) (by omega) c (by simp [hT])
  have hdif : (List.range 5).all (fun j => (encodeE j 20 != encodeE j 34) &&
    (encodeE j 31 != encodeE j 34)) = true := by decide
  have hz := List.all_eq_true.mp hdif i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, bne_iff_ne] at hz
  have hc : ([a,b,c].toFinset.erase c) = {a,b} := by
    ext v
    simp only [Finset.mem_erase, List.mem_toFinset, List.mem_cons,
      List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h,hv⟩
      exact hv.elim Or.inl (fun H=>H.elim Or.inr (fun h' => False.elim (h h')))
    · rintro (rfl | rfl)
      · exact ⟨hz.1,Or.inl rfl⟩
      · exact ⟨hz.2,Or.inr (Or.inl rfl)⟩
  rw [hT,hc] at hh
  apply zeroRim M a b c ha hb
  simpa using hh.symm
theorem loopCopy13 (M : Matroid Nat) (hcy : HostCycles M) (i : Nat) (hi : i < 5)
    (ha : r M {encodeE i 20} = 0) (hb : r M {encodeE i 31} = 0) :
    r M (E i) ≤ 13 := by
  have hr := zeroRimCopy M hcy i hi ha hb
  have hm := presentRim i
  have hjoin := rankJoin M ((seedImage i).erase (encodeE i 34))
    {encodeE i 34} ∅ (by simp) (by simp)
  have he : (seedImage i).erase (encodeE i 34) ∪ {encodeE i 34} = seedImage i := by
    ext x
    by_cases h : x = encodeE i 34
    · subst x
      simp [hm]
    · simp [h]
  rw [he,hr] at hjoin
  have hc := rCard M ((seedImage i).erase (encodeE i 34))
  rw [Finset.card_erase_of_mem hm] at hc
  have hcard : (seedImage i).card ≤ 14 := by
    have h := List.toFinset_card_le (DunceCover.seed.map (encodeE i))
    simpa only [seedImage, List.length_map, DunceCover.seed14.1] using h
  have hh := baseRank M hcy i hi
  omega
#print axioms eachRank14
#print axioms loopCopy13
def spokes : Finset Nat := {0,1,2,3,4}
theorem joinedRank (M : Matroid Nat) :
    r M (Finset.range 230) + r M {0,1}+r M {1,2}+r M {2,3}+r M {3,4}+r M {4,0} ≤
      r M spokes + r M (E 0)+r M (E 1)+r M (E 2)+r M (E 3)+r M (E 4) := by
  have g0 := grow M (A := spokes) (H := spokes) (E := E 0) (P := {0,1})
    (by exact subset_rfl) (by decide) (by decide)
  have g1 := grow M (A := spokes∪E 0) (H := spokes) (E := E 1) (P := {1,2})
    (by intro x hx; simp [hx]) (by decide) (by decide)
  have g2 := grow M (A := spokes∪E 0∪E 1) (H := spokes) (E := E 2) (P := {2,3})
    (by intro x hx; simp [hx]) (by decide) (by decide)
  have g3 := grow M (A := spokes∪E 0∪E 1∪E 2) (H := spokes) (E := E 3) (P := {3,4})
    (by intro x hx; simp [hx]) (by decide) (by decide)
  have g4 := grow M (A := spokes∪E 0∪E 1∪E 2∪E 3) (H := spokes) (E := E 4) (P := {4,0})
    (by intro x hx; simp [hx]) (by decide) (by decide)
  have hu : spokes∪E 0∪E 1∪E 2∪E 3∪E 4 = Finset.range 230 := by decide
  rw [hu] at g4
  omega
theorem pairCardCover (M : Matroid Nat) (hcy : HostCycles M) :
    r M (Finset.range 230) ≤ 67 := by
  have hs (i : Nat) : r M {i} ≤ 1 := by simpa using rCard M ({i} : Finset Nat)
  have hPath0 : r M spokes + r M {1}+r M {2}+r M {3} ≤ r M {0,1}+r M {1,2}+r M {2,3}+r M {3,4} := by
    have hp := pathBound M 0 1 2 3 4
    rw [show ({0,1,2,3,4} : Finset Nat) = spokes by decide] at hp
    exact hp
  have hPath1 : r M spokes + r M {2}+r M {3}+r M {4} ≤ r M {1,2}+r M {2,3}+r M {3,4}+r M {4,0} := by
    have hp := pathBound M 1 2 3 4 0
    rw [show ({1,2,3,4,0} : Finset Nat) = spokes by decide] at hp
    exact hp
  have hPath2 : r M spokes + r M {3}+r M {4}+r M {0} ≤ r M {2,3}+r M {3,4}+r M {4,0}+r M {0,1} := by
    have hp := pathBound M 2 3 4 0 1
    rw [show ({2,3,4,0,1} : Finset Nat) = spokes by decide] at hp
    exact hp
  have hPath3 : r M spokes + r M {4}+r M {0}+r M {1} ≤ r M {3,4}+r M {4,0}+r M {0,1}+r M {1,2} := by
    have hp := pathBound M 3 4 0 1 2
    rw [show ({3,4,0,1,2} : Finset Nat) = spokes by decide] at hp
    exact hp
  have hPath4 : r M spokes + r M {0}+r M {1}+r M {2} ≤ r M {4,0}+r M {0,1}+r M {1,2}+r M {2,3} := by
    have hp := pathBound M 4 0 1 2 3
    rw [show ({4,0,1,2,3} : Finset Nat) = spokes by decide] at hp
    exact hp
  have hz0 (a : r M {0} = 0) (b : r M {1} = 0) : r M (E 0) ≤ 13 :=
    loopCopy13 M hcy 0 (by decide) a b
  have hz1 (a : r M {1} = 0) (b : r M {2} = 0) : r M (E 1) ≤ 13 :=
    loopCopy13 M hcy 1 (by decide) a b
  have hz2 (a : r M {2} = 0) (b : r M {3} = 0) : r M (E 2) ≤ 13 :=
    loopCopy13 M hcy 2 (by decide) a b
  have hz3 (a : r M {3} = 0) (b : r M {4} = 0) : r M (E 3) ≤ 13 :=
    loopCopy13 M hcy 3 (by decide) a b
  have hz4 (a : r M {4} = 0) (b : r M {0} = 0) : r M (E 4) ≤ 13 :=
    loopCopy13 M hcy 4 (by decide) a b
  exact fiveArithmetic (r M (Finset.range 230)) (r M spokes)
    (r M {0}) (r M {1}) (r M {2}) (r M {3}) (r M {4})
    (r M {0,1}) (r M {1,2}) (r M {2,3}) (r M {3,4}) (r M {4,0})
    (r M (E 0)) (r M (E 1)) (r M (E 2)) (r M (E 3)) (r M (E 4))
    (joinedRank M) (hs 0) (hs 1) (hs 2) (hs 3) (hs 4)
    (rMono M (by decide)) (rMono M (by decide)) (rMono M (by decide)) (rMono M (by decide)) (rMono M (by decide)) (rMono M (by decide)) (rMono M (by decide)) (rMono M (by decide)) (rMono M (by decide)) (rMono M (by decide))
    (eachRank14 M hcy 0 (by decide)) (eachRank14 M hcy 1 (by decide)) (eachRank14 M hcy 2 (by decide)) (eachRank14 M hcy 3 (by decide)) (eachRank14 M hcy 4 (by decide))
    hz0 hz1 hz2 hz3 hz4 hPath0 hPath1 hPath2 hPath3 hPath4
theorem matroidUpper67 (M : Matroid Nat)
    (ground : M.E = (↑(Finset.range 230) : Set Nat))
    (hcycles : ∀ t < 185, ∀ e ∈ SlotProjection.T t,
      M.eRk (↑((SlotProjection.T t).toFinset.erase e) : Set Nat) =
        M.eRk (↑(SlotProjection.T t).toFinset : Set Nat)) : M.eRank ≤ (67 : ℕ∞) := by
  have h := pairCardCover M (fun t ht e he => congrArg ENat.toNat (hcycles t ht e he))
  rw [← M.eRk_ground,ground,← ENat.natCast_toNat (rFinite M (Finset.range 230))]
  change (↑(r M (Finset.range 230)) : ℕ∞) ≤ 67
  exact_mod_cast h
#print axioms joinedRank
#print axioms matroidUpper67
end SpokeRank

