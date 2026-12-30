import MathProofs.HasseJump.AnnotationCompare
import MathProofs.HasseJump.AnnotationTestCost

/-! # Testing capacity and support directly on the lists

A witness to a capacity violation provides its own colour. For support
it suffices to visit the listed requests, even when several requests
decode to the same pair.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire

variable (k : ℕ)

def hasPair (p : Mask) (i j : ℕ) :=
  p.any fun z => sameColour k i z.1 && sameColour k j z.2

def collision (z : Ports ℕ × Ports ℕ) :=
  sameColour k z.1.1 z.2.1 &&
    ((z.1.2.1 && z.2.2.1) || (z.1.2.2 && z.2.2.2))

def roomTest (s : StoreData (Ports ℕ)) := !(s.1.2.1.any (collision k))

def slotTest (out : Bool) (i : ℕ) (s : StoreData (Ports ℕ)) :=
  s.1.1.any fun x => sameColour k x.1 i && slot out x

def backedTest (p : Mask) (s t : StoreData (Ports ℕ)) :=
  p.all fun z => slotTest k true z.1 s && slotTest k false z.2 t

def guardTest (p q : Mask) (s t : StoreData (Ports ℕ)) :=
  backedTest k p s t && backedTest k q t s

variable [NeZero k]

private theorem sameColour_iff (i j : ℕ) :
    sameColour k i j = true ↔ colour k i = colour k j := tests_colour (k := k) i j

theorem mask_iff (p : Mask) (i j : Fin k) :
    maskRead k p i j = true ↔ ∃ z ∈ p, colour k z.1 = i ∧ colour k z.2 = j := by
  simp only [maskRead,decide_eq_true_eq,setRead,List.mem_toFinset,List.mem_map,
    Raw.relabel,Prod.mk.injEq]

theorem hasPair_eq (p : Mask) (i j : ℕ) :
    hasPair k p i j = maskRead k p (colour k i) (colour k j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasPair,List.any_eq_true,Bool.and_eq_true,sameColour_iff k,mask_iff]
  exact ⟨fun ⟨z,h,a,b⟩ => ⟨z,h,a.symm,b.symm⟩,fun ⟨z,h,a,b⟩ => ⟨z,h,a.symm,b.symm⟩⟩

theorem collision_iff (z : Ports ℕ × Ports ℕ) :
    collision k z = true ↔ ∃ (i : Fin k) (b : Bool),
      flagAt i b (portMap (colour k) z.1) = true ∧ flagAt i b (portMap (colour k) z.2) = true := by
  have flag (i : Fin k) (b : Bool) (x : Ports ℕ) :
      flagAt i b (portMap (colour k) x) = true ↔ colour k x.1 = i ∧ slot b x = true := by
    rw [flagAt,decide_eq_true_eq]
    rfl
  simp only [collision,Bool.and_eq_true,Bool.or_eq_true,sameColour_iff k,flag]
  constructor
  · rintro ⟨eq,h|h⟩
    · exact ⟨colour k z.1.1,false,⟨rfl,h.1⟩,eq.symm,h.2⟩
    · exact ⟨colour k z.1.1,true,⟨rfl,h.1⟩,eq.symm,h.2⟩
  · rintro ⟨i,b,⟨u,h⟩,v,l⟩
    refine ⟨u.trans v.symm,?_⟩
    cases b
    · exact Or.inl ⟨h,l⟩
    · exact Or.inr ⟨h,l⟩

theorem roomTest_eq (s : StoreData (Ports ℕ)) :
    roomTest k s = room (storeRead (portMap (colour k)) s) := by
  let e := portMap (colour k)
  apply Bool.eq_iff_iff.mpr
  rw [roomTest,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.any_eq_true,room]
  simp only [decide_eq_true_eq]
  change _ ↔ ∀ i b, ¬ incident (s.1.2.1.map (Raw.relabel e)).toFinset
    (flagAt i b) (flagAt i b) = true
  simp only [incident,decide_eq_true_eq,List.mem_toFinset,collision_iff k]
  constructor
  · rintro h i b ⟨y,hy,f⟩
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact h ⟨z,hz,i,b,f⟩
  · rintro h ⟨z,hz,i,b,f⟩
    exact h i b ⟨Raw.relabel e z,List.mem_map.mpr ⟨z,hz,rfl⟩,f⟩

theorem slotTest_eq (out : Bool) (i : ℕ) (s : StoreData (Ports ℕ)) :
    slotTest k out i s =
      occupied (storeRead (portMap (colour k)) s).1 (flagAt (colour k i) out) := by
  have test : (fun x : Ports ℕ => sameColour k x.1 i && slot out x) =
      flagAt (colour k i) out ∘ portMap (colour k) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true,sameColour_iff k,Function.comp_apply,flagAt,decide_eq_true_eq] <;> rfl
  rw [slotTest,test]
  exact Tests.any_eq (portMap (colour k)) s.1 (flagAt (colour k i) out)

theorem backedTest_eq (p : Mask) (s t : StoreData (Ports ℕ)) :
    backedTest k p s t = backed (maskRead k p)
      (storeRead (portMap (colour k)) s) (storeRead (portMap (colour k)) t) := by
  apply Bool.eq_iff_iff.mpr
  simp only [backedTest,List.all_eq_true,Bool.and_eq_true,slotTest_eq k,
    backed,decide_eq_true_eq,mask_iff k]
  constructor
  · rintro h i j ⟨z,hz,rfl,rfl⟩
    exact h z hz
  · exact fun h z hz => h _ _ ⟨z,hz,rfl,rfl⟩

theorem guardTest_eq (p q : Mask) (s t : StoreData (Ports ℕ)) :
    guardTest k p q s t = guardBit (maskRead k p) (maskRead k q)
      (storeRead (portMap (colour k)) s) (storeRead (portMap (colour k)) t) := by
  rw [guardTest,backedTest_eq k,backedTest_eq k,guardBit]

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
