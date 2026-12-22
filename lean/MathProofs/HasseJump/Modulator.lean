import MathProofs.HasseJump.StarLift
import MathProofs.HasseJump.Codes

/-! # Computing the lifted deletion list alongside the order matrix -/
namespace HasseJump
open HasseTreedepth Param Finset Relation

def doubleList (l : List ℕ) := l.flatMap fun x => [2*x, 2*x+1]

theorem mem_doubleList (l : List ℕ) (x : ℕ) (b : Bool) :
    2*x + b.toNat ∈ doubleList l ↔ x ∈ l := by
  simp only [doubleList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨y, hy, h⟩
    have : x = y := by cases b <;> simp at h <;> omega
    exact this.symm ▸ hy
  · intro h
    exact ⟨x, h, by cases b <;> simp⟩

theorem pts_doubleList {M : CostModel} : PTS M doubleList := by
  have h : PTS M (fun p : List ℕ × ℕ => 2 * p.2) := (PTS.const 2).mul PTS.snd
  exact PTS.flatMap₂ PTS.ident (PTS.cons' h (PTS.cons' (h.add (PTS.const 1)) (PTS.const [])))

theorem pts_liftWithDeletion {M : CostModel} :
    PTS M (fun p : PosetCode × List ℕ => (liftCode p.1, doubleList p.2)) :=
  (PTS.fst.comp pts_liftCode).pair (PTS.snd.comp pts_doubleList)

private theorem transferAfter {X Y : Type*} (f : Y ≃ X) {G : X → X → Prop} {H : Y → Y → Prop}
    {A : Finset X} {B : Finset Y} (ha : ∀ y, y ∈ B ↔ f y ∈ A)
    (he : ∀ y z, H y z ↔ G (f y) (f z)) (hf : ForestAfter G A) (hd : FiveAfter G A) :
    B.card = A.card ∧ ForestAfter H B ∧ FiveAfter H B := by
  have eq : B.map f.toEmbedding = A := by
    ext x
    obtain ⟨y, rfl⟩ := f.surjective x
    exact (mem_map' f.toEmbedding).trans (ha y)
  refine ⟨by rw [← eq, card_map], ?_, ?_⟩
  · intro s hs h
    obtain ⟨x, hx, leaf⟩ := hf (s.map f.toEmbedding) hs.map (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      exact mt (ha y).mpr (h y hy))
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    exact ⟨y, hy, fun u hu v hv a b => f.injective (leaf (f u) (mem_map_of_mem f.toEmbedding hu)
      (f v) (mem_map_of_mem f.toEmbedding hv) ((he y u).mp a) ((he y v).mp b))⟩
  · intro x y hx hy path
    have walk : ReflTransGen (surviving G A) (f x) (f y) := by
      clear hy
      induction path with
      | refl => exact .refl
      | tail _ step ih =>
        exact ih.tail ⟨mt (ha _).mpr step.1, mt (ha _).mpr step.2.1, (he _ _).mp step.2.2⟩
    obtain ⟨a,b,c,d,h⟩ := hd _ _ (mt (ha _).mpr hx) (mt (ha _).mpr hy) walk
    obtain ⟨a, rfl⟩ := f.surjective a
    obtain ⟨b, rfl⟩ := f.surjective b
    obtain ⟨c, rfl⟩ := f.surjective c
    obtain ⟨d, rfl⟩ := f.surjective d
    exact ⟨a,b,c,d, by simpa only [ha, he, f.injective.eq_iff] using h⟩

/-- Decode a list of indices as a set on the indicated vertex type. -/
def deletionSet (n : ℕ) (l : List ℕ) := univ.filter fun x : Fin n => x.val ∈ l

theorem coded_modulator (P : PosetCode) [IsStrictOrder (Fin P.N) P.rel] (l : List ℕ)
    (D : StarDeletion (HasseAdj P.rel) (deletionSet P.N l)) :
    let B := deletionSet (2 * P.N) (doubleList l)
    B.card = 2 * (deletionSet P.N l).card ∧ ForestAfter (HasseAdj (liftCode P).rel) B ∧
      FiveAfter (HasseAdj (liftCode P).rel) B := by
  obtain ⟨hc, hf, hd⟩ := star_modulator_lift D
  rw [← hc]
  apply transferAfter (copyE P).symm _ _ hf hd
  · intro y
    obtain ⟨⟨x,b⟩, rfl⟩ := (copyE P).surjective y
    simp only [deletionSet, mem_filter, mem_univ, true_and, mem_product, and_true,
      Equiv.symm_apply_apply]
    exact mem_doubleList l x.val b
  · intro y z
    have cv (u v : Fin (2 * P.N)) : Covers (liftCode P).rel u v ↔
        Covers (LiftRel (Covers P.rel)) ((copyE P).symm u) ((copyE P).symm v) := by
      refine and_congr (rel_liftCode P u v) ⟨?_, ?_⟩
      · intro h t
        obtain ⟨i, rfl⟩ := (copyE P).symm.surjective t
        exact fun a b => h i ((rel_liftCode P _ _).mpr a) ((rel_liftCode P _ _).mpr b)
      · exact fun h i a b => h _ ((rel_liftCode P _ _).mp a) ((rel_liftCode P _ _).mp b)
    exact or_congr (cv y z) (cv z y)

end HasseJump
