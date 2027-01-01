import MathProofs.HasseJump.BagSelectSupport
import MathProofs.HasseJump.BagSelectTraceBound

/-! # A bound on the actual intermediate tables

An alphabet for the analysis only. Products in the sweep visit
stored keys. No step enumerates functions on the boundary.
-/

namespace HasseJump.Frontier.Detour.Select.Colour
open Finset Guide Mass

variable {n : ℕ} {G : Graph n} {V A U C : Area n} {p : Query n} {t : GuideTree n}
    {s : Mass.Table (State n)}

def marksUniverse (A : Area n) := range (n+1) ×ˢ A.powerset

theorem tally_mem (A X : Area n) : tally A X ∈ marksUniverse A :=
  mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    ((card_le_univ X).trans_eq (Fintype.card_fin n))),mem_powerset.mpr inter_subset_right⟩

def alphabet (A : Area n) : Finset (State n) :=
  let T := marksUniverse A
  let R := traceUniverse A
  (cube A ×ˢ (univ : Finset Bool) ×ˢ T ×ˢ T ×ˢ T ×ˢ T ×ˢ R ×ˢ R).image fun
    (m,q,i,j,a,b,x,y) => ⟨m,q,i,j,a,b,x,y⟩

theorem summary_mem (sym : ∀ x y, G x y = G y x) (z : Triple n) :
    summary G V A U C p z ∈ alphabet A := by
  refine mem_image.mpr ⟨(mask A z,decide (Legal G V U p z),tally A (z.1 ∩ V),
    tally A ((z.1 \ C) ∩ V),tally A (hits G z.1 z.2.1),tally A (hits G z.1 z.2.2),
    traces G A (z.2.1 ∩ V),traces G A (z.2.2 ∩ V)),?_,rfl⟩
  simp only [mem_product]
  exact ⟨mask_mem _ _,mem_univ _,tally_mem _ _,tally_mem _ _,tally_mem _ _,tally_mem _ _,
    mem_traceUniverse sym,mem_traceUniverse sym⟩

def limit (n a : ℕ) : ℕ :=
  8^a * 2 * ((n+1)*2^a)^4 * ((a+1)^a*4)^2

theorem cube_card (A : Area n) : (cube A).card = 8^A.card := by
  simp only [cube,card_product,card_powerset,← mul_pow]
  rfl

theorem alphabet_card (A : Area n) : (alphabet A).card ≤ limit n A.card := by
  unfold alphabet
  refine card_image_le.trans ?_
  simp only [marksUniverse,card_product,card_range,card_powerset,card_univ,Fintype.card_bool,
    cube_card,limit]
  have h := traceUniverse_card A
  calc
    _ ≤ 8^A.card * (2 * (((n+1)*2^A.card) * (((n+1)*2^A.card) *
        (((n+1)*2^A.card) * (((n+1)*2^A.card) * (((A.card+1)^A.card*4) *
        ((A.card+1)^A.card*4))))))) := by gcongr
    _ = _ := by ring

theorem Counts.card (cs : Counts G V A U C p s) (pack : Mass.Packed s)
    (sym : ∀ x y, G x y = G y x) : s.card ≤ limit n A.card := by
  refine (card_le_card_of_injOn Prod.fst ?_ pack.2).trans (alphabet_card A)
  intro r m
  obtain ⟨z,_,eq⟩ := cs.support pack m
  rw [← eq]
  exact summary_mem sym z

theorem covered_sym (sym : ∀ x y, G x y = G y x) (t : GuideTree n) (x y : Fin n) :
    covered G t x y = covered G t y x := by
  apply Bool.eq_iff_iff.mpr
  rw [covered_iff,covered_iff,sym x y]
  refine and_congr_right fun _ => ?_
  exact ⟨fun ⟨q,m,a,b⟩ => ⟨q,m,b,a⟩,fun ⟨q,m,a,b⟩ => ⟨q,m,b,a⟩⟩

theorem sweep_card (sym : ∀ x y, G x y = G y x) (links : t.Linked) :
    (sweep G U C p t).card ≤ limit n t.bag.card :=
  (sweep_counts links).card sweep_packed (covered_sym sym t)

end HasseJump.Frontier.Detour.Select.Colour
