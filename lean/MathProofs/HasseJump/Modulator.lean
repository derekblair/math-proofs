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

/-- Decode a list of indices as a set on the indicated vertex type. -/
def deletionSet (n : ℕ) (l : List ℕ) := univ.filter fun x : Fin n => x.val ∈ l

theorem copy_deleted (P : PosetCode) (l : List ℕ) (y : Fin (2 * P.N)) :
    y ∈ deletionSet (2 * P.N) (doubleList l) ↔
      (copyE P).symm y ∈ deletionSet P.N l ×ˢ (univ : Finset Bool) := by
  obtain ⟨⟨x,b⟩, rfl⟩ := (copyE P).surjective y
  simp only [deletionSet, mem_filter, mem_univ, true_and, mem_product, and_true,
    Equiv.symm_apply_apply]
  exact mem_doubleList l x.val b

theorem copy_adj (P : PosetCode) (y z : Fin (2 * P.N)) :
    HasseAdj (liftCode P).rel y z ↔
      PairGraph.lifted P.rel ((copyE P).symm y) ((copyE P).symm z) := by
  have cv (u v : Fin (2 * P.N)) : Covers (liftCode P).rel u v ↔
      Covers (LiftRel (Covers P.rel)) ((copyE P).symm u) ((copyE P).symm v) := by
    refine and_congr (rel_liftCode P u v) ⟨?_, ?_⟩
    · intro h t
      obtain ⟨i, rfl⟩ := (copyE P).symm.surjective t
      exact fun a b => h i ((rel_liftCode P _ _).mpr a) ((rel_liftCode P _ _).mpr b)
    · exact fun h i a b => h _ ((rel_liftCode P _ _).mp a) ((rel_liftCode P _ _).mp b)
  exact or_congr (cv y z) (cv z y)

theorem card_double_deletion (P : PosetCode) (l : List ℕ) :
    (deletionSet (2*P.N) (doubleList l)).card = 2 * (deletionSet P.N l).card := by
  have eq : (deletionSet (2*P.N) (doubleList l)).map (copyE P).symm.toEmbedding =
      deletionSet P.N l ×ˢ (univ : Finset Bool) := by
    ext x
    obtain ⟨y,rfl⟩ := (copyE P).symm.surjective x
    exact (mem_map' (f := (copyE P).symm.toEmbedding)).trans (copy_deleted P l y)
  simpa only [card_map,card_product,card_univ,Fintype.card_bool,Nat.mul_comm] using
    congrArg Finset.card eq

section Relabel
variable {X Y : Type*} (f : Y ≃ X) {G : X → X → Prop} {H : Y → Y → Prop}
    {A : Finset X} {B : Finset Y} (ha : ∀ y, y ∈ B ↔ f y ∈ A)
    (he : ∀ y z, H y z ↔ G (f y) (f z))

include ha he

theorem ForestAfter.pull (hf : ForestAfter G A) : ForestAfter H B := by
  intro s hs h
  obtain ⟨x, hx, leaf⟩ := hf (s.map f.toEmbedding) hs.map (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    exact mt (ha y).mpr (h y hy))
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
  exact ⟨y, hy, fun u hu v hv a b => f.injective (leaf (f u) (mem_map_of_mem f.toEmbedding hu)
    (f v) (mem_map_of_mem f.toEmbedding hv) ((he y u).mp a) ((he y v).mp b))⟩

theorem forest_relabel : ForestAfter H B ↔ ForestAfter G A := by
  refine ⟨fun h => ForestAfter.pull f.symm ?_ ?_ h,ForestAfter.pull f ha he⟩
  · intro x
    rw [ha,Equiv.apply_symm_apply]
  · intro x y
    rw [he,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem surviving_walk {x y : Y} (path : ReflTransGen (surviving H B) x y) :
    ReflTransGen (surviving G A) (f x) (f y) := by
  induction path with
  | refl => exact .refl
  | tail _ step ih =>
    exact ih.tail ⟨mt (ha _).mpr step.1, mt (ha _).mpr step.2.1, (he _ _).mp step.2.2⟩

theorem FiveAfter.pull (hd : FiveAfter G A) : FiveAfter H B := by
  intro x y hx hy path
  have walk := surviving_walk f ha he path
  obtain ⟨a,b,c,d,h⟩ := hd _ _ (mt (ha _).mpr hx) (mt (ha _).mpr hy) walk
  obtain ⟨a, rfl⟩ := f.surjective a
  obtain ⟨b, rfl⟩ := f.surjective b
  obtain ⟨c, rfl⟩ := f.surjective c
  obtain ⟨d, rfl⟩ := f.surjective d
  exact ⟨a,b,c,d, by simpa only [ha, he, f.injective.eq_iff] using h⟩

end Relabel

theorem coded_forest_iff (P : PosetCode) [IsStrictOrder (Fin P.N) P.rel] (l : List ℕ) :
    ForestAfter (HasseAdj (liftCode P).rel) (deletionSet (2*P.N) (doubleList l)) ↔
      ForestAfter (HasseAdj P.rel) (deletionSet P.N l) :=
  (forest_relabel (copyE P).symm (copy_deleted P l) (copy_adj P)).trans forest_pairs_iff

theorem coded_modulator (P : PosetCode) [IsStrictOrder (Fin P.N) P.rel] (l : List ℕ)
    (D : StarDeletion (HasseAdj P.rel) (deletionSet P.N l)) :
    let B := deletionSet (2 * P.N) (doubleList l)
    B.card = 2 * (deletionSet P.N l).card ∧ ForestAfter (HasseAdj (liftCode P).rel) B ∧
      FiveAfter (HasseAdj (liftCode P).rel) B := by
  exact ⟨card_double_deletion P l, (coded_forest_iff P l).mpr D.forest,
    FiveAfter.pull (copyE P).symm (copy_deleted P l) (copy_adj P) (five_lift D)⟩

end HasseJump
