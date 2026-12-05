import Mathproofs.Combinatorics.HammingBurningCertificates
import Mathproofs.Combinatorics.HammingBurningAnchors

namespace HammingCover
open TernaryCover

theorem denseOutsideThree_byMultiplicity (cs : List Triple) :
    denseOutsideThree cs =
      denseOutsideThree
        ((groupedKinds (kindMultiplicity (cs.map tripleKind))).map representative) := by
  have h :
      denseOutsideThree cs =
        mass bump3 (fun v => fits [4,5,6] (List.ofFn v)) cs (fun _ => 0) := by
    unfold denseOutsideThree denseCount
    exact denseMassCorrect bump3 (fun v => fits [4,5,6] (List.ofFn v))
      [4,5,6] rfl (fun _ h => h) (fun _ => 1)
      (by intro v h; unfold TernaryCover.bit; rw [h]; rfl) rfl cs
  rw [h, dense_normalThree_mass]
  exact triple_mass_eq_grouped _ _ _

theorem denseOutsideThree_grouped_view (cs : List Triple) (x a b c d : Nat)
    (ht : kindMultiplicity (cs.map tripleKind) = (x,a,b,c,d)) :
    denseOutsideThree cs = denseOutsideThree (groupedThree x a b c d) := by
  rw [denseOutsideThree_byMultiplicity cs, ht]
  rfl

theorem size_of_triple_multiplicity (cs : List Triple) (x a b c d : Nat)
    (ht : kindMultiplicity (cs.map tripleKind) = (x,a,b,c,d)) :
    x+a+b+c+d = cs.length := by
  have hl := kind_multiplicity_length (cs.map tripleKind)
  rw [ht] at hl
  simpa using hl

theorem firstStage_h12 (cs : List Triple)
    (hn : cs.length = 12) (hm : denseOutsideThree cs ≤ 47646) :
    kindMultiplicity (cs.map tripleKind) ∈
      [(0,0,0,0,12), (0,0,0,1,11), (0,0,0,2,10), (0,0,0,3,9), (0,0,1,0,11),
       (0,0,1,1,10), (0,0,2,0,10), (0,1,0,0,11), (0,1,0,1,10)] := by
  rcases ht : kindMultiplicity (cs.map tripleKind) with ⟨x,a,b,c,d⟩
  try rw [ht]
  have hsum := (size_of_triple_multiplicity cs x a b c d ht).trans hn
  have hmass := denseOutsideThree_grouped_view cs x a b c d ht
  rw [hmass] at hm
  apply groupedThree_first_certificate x a b c d hsum hm
  · simpa only [groupedThree, groupedKinds, List.replicate_zero, List.nil_append,
      List.append_nil, List.map_append, List.map_replicate, representative]
      using h12coarsening_anchor_0
  · simpa only [groupedThree, groupedKinds, List.replicate_zero, List.nil_append,
      List.append_nil, List.map_append, List.map_replicate, representative]
      using h12coarsening_anchor_1
  · simpa only [groupedThree, groupedKinds, List.replicate_zero, List.nil_append,
      List.append_nil, List.map_append, List.map_replicate, representative]
      using h12coarsening_anchor_2
  · simpa only [groupedThree, groupedKinds, List.replicate_zero, List.nil_append,
      List.append_nil, List.map_append, List.map_replicate, representative]
      using h12coarsening_anchor_3
  · simpa only [groupedThree, groupedKinds, List.replicate_zero, List.nil_append,
      List.append_nil, List.map_append, List.map_replicate, representative]
      using h12coarsening_anchor_4
  · simpa only [groupedThree, groupedKinds, List.replicate_zero, List.nil_append,
      List.append_nil, List.map_append, List.map_replicate, representative]
      using h12coarsening_anchor_5
  · simpa only [groupedThree, groupedKinds, List.replicate_zero, List.nil_append,
      List.append_nil, List.map_append, List.map_replicate, representative]
      using h12coarsening_anchor_6
  · simpa only [groupedThree, groupedKinds, List.replicate_zero, List.nil_append,
      List.append_nil, List.map_append, List.map_replicate, representative]
      using h12coarsening_anchor_7

end HammingCover

#print axioms HammingCover.firstStage_h12


namespace TernaryCover

def matchTally : List Digit → List Digit → Nat
  | x::xs, y::ys => bit (decide (y = x)) + matchTally xs ys
  | _, _ => 0

theorem hamming_add_matches (a b : List Digit) (h : a.length = b.length) :
    hamming a b + matchTally a b = a.length := by
  induction a generalizing b with
  | nil => cases b <;> simp [hamming,matchTally] at h ⊢
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      have h' : xs.length = ys.length := by simpa using h
      have hh := ih ys h'
      by_cases hxy : x = y
      · subst y
        simp [hamming,matchTally,bit] at ⊢
        omega
      · have hyx : y ≠ x := fun hy => hxy hy.symm
        simp [hamming,matchTally,bit,hxy,hyx] at ⊢
        omega

theorem run_coordinate_matches {α : Type} {m : Nat}
    (step : α → Digit → Vec m) (i : Fin m) (symbol : α → Digit)
    (hs : ∀ c d, step c d i = bit (decide (d = symbol c)))
    (cs : List α) (w : List Digit) (v : Vec m) :
    run step v cs w i = v i + matchTally (cs.map symbol) w := by
  induction cs generalizing w v with
  | nil => cases w <;> simp [run,matchTally]
  | cons c cs ih =>
    cases w with
    | nil => simp [run,matchTally]
    | cons d ds =>
      simp only [run, List.map_cons, matchTally]
      rw [ih, plus, hs, Nat.add_assoc]

theorem member_word_length {w : List Digit} {n : Nat} (hw : w ∈ words n) :
    w.length = n := by
  induction n generalizing w with
  | zero => simpa [words] using hw
  | succ n ih =>
    simp only [words, List.mem_append, List.mem_map, or_assoc] at hw
    rcases hw with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩ <;>
      simp [ih hv]

end TernaryCover

#print axioms TernaryCover.run_coordinate_matches
#print axioms TernaryCover.hamming_add_matches
#print axioms TernaryCover.member_word_length


namespace H12PackedBridge

theorem fold_min_le_start {α : Type} (f : α → Nat) (xs : List α) (z : Nat) :
    xs.foldl (fun n x => min n (f x)) z ≤ z := by
  induction xs generalizing z with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (ih _) (Nat.min_le_left _ _)

theorem fold_min_le_member {α : Type} (f : α → Nat) (xs : List α)
    (z : Nat) (x : α) (hx : x ∈ xs) :
    xs.foldl (fun n y => min n (f y)) z ≤ f x := by
  induction xs generalizing z with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst y
      simp only [List.foldl_cons]
      exact Nat.le_trans (fold_min_le_start f ys _) (Nat.min_le_right _ _)
    · simp only [List.foldl_cons]
      exact ih _ h

theorem h12_numeric_fourth_lower (p : H12Packed.Profile) (s : H12Packed.Split4)
    (hp : p ∈ H12Packed.fourthProfiles)
    (hs : s ∈ H12Packed.split4s p) : 12333 < H12Packed.profile4 s := by
  have hm : H12Packed.fourthStats p ∈ H12Packed.allFourthStats :=
    List.mem_map.mpr ⟨p,hp,rfl⟩
  have hgood : 12333 < (H12Packed.fourthStats p).2 :=
    of_decide_eq_true (List.all_eq_true.mp H12Packed.noFourthSurvivors _ hm)
  exact Nat.lt_of_lt_of_le hgood (fold_min_le_member H12Packed.profile4 _ _ _ hs)

end H12PackedBridge

#print axioms H12PackedBridge.h12_numeric_fourth_lower


namespace HammingCover
open TernaryCover

theorem quadBlocks_realizes (s : H12Packed.Split4) :
    (quadBlocks s).map quadRepresentative = H12PackedBridge.profileCols s := by
  simp [quadBlocks, quadBlock, quadRepresentative, representative,
    H12PackedBridge.profileCols, H12PackedBridge.groupCols, List.map_append]

theorem denseFour_survivor_bound (cols : List QuadColumn) (h : cols.length = 12)
    (hp : kindMultiplicity ((cols.map Prod.fst).map tripleKind) ∈ H12Packed.fourthProfiles) :
    12333 < denseOutsideFour cols := by
  let ks := cols.map quadKind
  let s := fourthHistogram ks
  have ha : ∀ p ∈ H12Packed.fourthProfiles, p.1 = 0 := by decide
  have hz : (ks.map Prod.fst).count .aaa = 0 := by
    change ((cols.map quadKind).map Prod.fst).count .aaa = 0
    rw [firstKind_map_quadKind]
    exact ha _ hp
  have hs : s ∈ H12Packed.split4s (kindMultiplicity ((cols.map Prod.fst).map tripleKind)) := by
    rw [← firstKind_map_quadKind]
    exact fourthHistogram_mem ks
  have hp' : ks.Perm (quadBlocks s) := quadKinds_perm_blocks ks hz
  have hl : (H12PackedBridge.profileCols s).length = 12 := by
    rw [← quadBlocks_realizes, List.length_map, ← hp'.length_eq]
    simpa [ks] using h
  have he : denseOutsideFour cols = denseOutsideFour (H12PackedBridge.profileCols s) := by
    rw [denseOutsideFour_mass, denseOutsideFour_mass, ← quadBlocks_realizes, mass_map_local]
    change mass bump4 (fun v => fits [4,5,6,7] (List.ofFn v)) cols (fun _ => 0) =
      mass (fun k => bump4 (quadRepresentative k)) _ (quadBlocks s) (fun _ => 0)
    rw [normalize_quad_columns]
    exact mass_perm _ _ hp' _
  calc
    12333 < H12Packed.profile4 s := H12PackedBridge.h12_numeric_fourth_lower _ _ hp hs
    _ = denseOutsideFour (H12PackedBridge.profileCols s) := H12PackedBridge.profile4_mass s hl
    _ = denseOutsideFour cols := he.symm

theorem h12_dense_split (cols : List QuadColumn) (h : cols.length = 12) :
    47646 < denseOutsideThree (cols.map Prod.fst) ∨ 12333 < denseOutsideFour cols := by
  by_cases hh : 47646 < denseOutsideThree (cols.map Prod.fst)
  · exact Or.inl hh
  · exact Or.inr (denseFour_survivor_bound cols h
      (firstStage_h12 (cols.map Prod.fst) (by simpa only [List.length_map] using h)
        (Nat.le_of_not_gt hh)))

end HammingCover

#print axioms HammingCover.h12_dense_split


namespace TernaryCover

theorem count_congr_on_words {α : Type} {p q : α → Bool} {xs : List α}
    (h : ∀ w ∈ xs, p w = q w) : count p xs = count q xs := by
  apply Nat.le_antisymm
  · apply count_mono
    intro w hw hp
    rwa [← h w hw]
  · apply count_mono
    intro w hw hq
    rwa [h w hw]

theorem balance_run_12 {α : Type} {m : Nat}
    (step : α → Digit → Vec m) (i : Fin m) (f : α → Digit)
    (hs : ∀ c d, step c d i = bit (decide (d = f c)))
    (cs : List α) (w : List Digit)
    (hc : cs.length = 12) (hw : w.length = 12) :
    run step (fun _ => 0) cs w i + hamming (cs.map f) w = 12 := by
  rw [run_coordinate_matches step i f hs]
  have h := hamming_add_matches (cs.map f) w (by simp [hc,hw])
  simp only [List.length_map, hc] at h
  omega

theorem decide_miss_of_balance (m d lim r : Nat) (h : m+d = 12)
    (hs : lim + r = 12) : decide (m < lim) = !decide (d ≤ r) := by
  by_cases hd : d ≤ r
  · have hn : ¬ m < lim := by omega
    simp [hd,hn]
  · have hy : m < lim := by omega
    simp [hd,hy]

def threeBalls (cs : List Triple) : List (List Digit → Bool) :=
  [inHammingBall (cs.map Prod.fst) 8,
   inHammingBall (cs.map (fun q => q.2.1)) 7,
   inHammingBall (cs.map (fun q => q.2.2)) 6]

def fourthBall (cs : List QuadColumn) : List Digit → Bool :=
  inHammingBall (cs.map Prod.snd) 5

end TernaryCover

namespace HammingCover
open TernaryCover

theorem denseThree_eq_outside (cs : List Triple) (hc : cs.length = 12) :
    denseOutsideThree cs = count (outside (threeBalls cs)) (words 12) := by
  rw [denseOutsideThree_counts, hc]
  apply count_congr_on_words
  intro w hw
  have hw' := member_word_length hw
  let M := run bump3 (fun _ => 0) cs w
  have h0 : M 0 + hamming (cs.map Prod.fst) w = 12 :=
    balance_run_12 bump3 0 Prod.fst (by intro c d; rfl) cs w hc hw'
  have h1 : M 1 + hamming (cs.map (fun q => q.2.1)) w = 12 :=
    balance_run_12 bump3 1 (fun q => q.2.1) (by intro c d; rfl) cs w hc hw'
  have h2 : M 2 + hamming (cs.map (fun q => q.2.2)) w = 12 :=
    balance_run_12 bump3 2 (fun q => q.2.2) (by intro c d; rfl) cs w hc hw'
  change (decide (M 0 < 4) && (decide (M 1 < 5) && (decide (M 2 < 6) && true))) =
    !(decide (hamming (cs.map Prod.fst) w ≤ 8) ||
      (decide (hamming (cs.map (fun q => q.2.1)) w ≤ 7) ||
      (decide (hamming (cs.map (fun q => q.2.2)) w ≤ 6) || false)))
  rw [decide_miss_of_balance _ _ 4 8 h0 rfl,
      decide_miss_of_balance _ _ 5 7 h1 rfl, decide_miss_of_balance _ _ 6 6 h2 rfl]
  generalize decide (hamming (cs.map Prod.fst) w ≤ 8) = a
  generalize decide (hamming (cs.map (fun q => q.2.1)) w ≤ 7) = b
  generalize decide (hamming (cs.map (fun q => q.2.2)) w ≤ 6) = c
  cases a <;> cases b <;> cases c <;> rfl

theorem denseFour_eq_outside (cs : List QuadColumn) (hc : cs.length = 12) :
    denseOutsideFour cs =
      count (outside (threeBalls (cs.map Prod.fst) ++ [fourthBall cs])) (words 12) := by
  rw [denseOutsideFour_counts, hc]
  apply count_congr_on_words
  intro w hw
  have hw' := member_word_length hw
  let M := run bumpFour (fun _ => 0) cs w
  have h0 : M 0 + hamming (cs.map (fun q => q.1.1)) w = 12 :=
    balance_run_12 bumpFour 0 (fun q => q.1.1) (by intro c d; rfl) cs w hc hw'
  have h1 : M 1 + hamming (cs.map (fun q => q.1.2.1)) w = 12 :=
    balance_run_12 bumpFour 1 (fun q => q.1.2.1) (by intro c d; rfl) cs w hc hw'
  have h2 : M 2 + hamming (cs.map (fun q => q.1.2.2)) w = 12 :=
    balance_run_12 bumpFour 2 (fun q => q.1.2.2) (by intro c d; rfl) cs w hc hw'
  have h3 : M 3 + hamming (cs.map Prod.snd) w = 12 :=
    balance_run_12 bumpFour 3 Prod.snd (by intro c d; rfl) cs w hc hw'
  simp only [threeBalls, fourthBall, List.map_map, Function.comp_def]
  change (decide (M 0 < 4) && (decide (M 1 < 5) &&
      (decide (M 2 < 6) && (decide (M 3 < 7) && true)))) =
    !(decide (hamming (cs.map (fun q => q.1.1)) w ≤ 8) ||
      (decide (hamming (cs.map (fun q => q.1.2.1)) w ≤ 7) ||
      (decide (hamming (cs.map (fun q => q.1.2.2)) w ≤ 6) ||
      (decide (hamming (cs.map Prod.snd) w ≤ 5) || false))))
  rw [decide_miss_of_balance _ _ 4 8 h0 rfl, decide_miss_of_balance _ _ 5 7 h1 rfl,
      decide_miss_of_balance _ _ 6 6 h2 rfl, decide_miss_of_balance _ _ 7 5 h3 rfl]
  generalize decide (hamming (cs.map (fun q => q.1.1)) w ≤ 8) = a
  generalize decide (hamming (cs.map (fun q => q.1.2.1)) w ≤ 7) = b
  generalize decide (hamming (cs.map (fun q => q.1.2.2)) w ≤ 6) = c
  generalize decide (hamming (cs.map Prod.snd) w ≤ 5) = d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

end HammingCover


namespace TernaryCover

def zipQuad : List Digit → List Digit → List Digit → List Digit → List QuadColumn
  | a::as,b::bs,c::cs,d::ds => ((a,b,c),d) :: zipQuad as bs cs ds
  | _,_,_,_ => []

theorem zipQuad_project (a b c d : List Digit)
    (hb : b.length = a.length) (hc : c.length = a.length) (hd : d.length = a.length) :
    ((zipQuad a b c d).map Prod.fst).map Prod.fst = a ∧
    ((zipQuad a b c d).map Prod.fst).map (fun q => q.2.1) = b ∧
    ((zipQuad a b c d).map Prod.fst).map (fun q => q.2.2) = c ∧
    (zipQuad a b c d).map Prod.snd = d := by
  induction a generalizing b c d with
  | nil => cases b <;> cases c <;> cases d <;> simp_all [zipQuad]
  | cons x xs ih =>
    cases b <;> cases c <;> cases d <;> simp_all [zipQuad]

/-- Ordered Hamming balls of radii k-1,k-2,...,0 cover all words. -/
def HasHammingBurningCover (n k : Nat) : Prop :=
  ∃ center : Fin k → List Digit, (∀ i, (center i).length = n) ∧
    ∀ w ∈ words n, ∃ i : Fin k, hamming (center i) w ≤ k-1-i.val

theorem hammingBurning_mono (n k l : Nat) (hkl : k ≤ l) :
    HasHammingBurningCover n k → HasHammingBurningCover n l := by
  rintro ⟨c,hc,cover⟩
  let f : Fin l → List Digit := fun i =>
    if hi : i.val < k then c ⟨i.val,hi⟩ else List.replicate n .a
  refine ⟨f,?_,?_⟩
  · intro i
    unfold f
    split <;> simp [hc]
  · intro w hw
    obtain ⟨i,hi⟩ := cover w hw
    refine ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hkl⟩,?_⟩
    have hval : f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkl⟩ = c i := by
      simp [f, i.isLt]
    rw [hval]
    change hamming (c i) w ≤ l-1-i.val
    exact Nat.le_trans hi (by omega)

theorem hamming12_has_ten : HasHammingBurningCover 12 10 := by
  let c : Fin 10 → List Digit := fun i => List.replicate 12
    (if i.val = 0 then .a else if i.val = 1 then .b else .c)
  refine ⟨c,?_,?_⟩
  · intro i
    simp [c]
  · intro w hw
    rcases ten_cover_by_three_constants w (member_word_length hw) with h | h | h
    · exact ⟨0, by simpa [c] using h⟩
    · exact ⟨1, by simpa [c] using h⟩
    · exact ⟨2, by simpa [c] using h⟩

theorem hamming12_no_nine : ¬ HasHammingBurningCover 12 9 := by
  rintro ⟨c,hc,hcover⟩
  let q := zipQuad (c 0) (c 1) (c 2) (c 3)
  obtain ⟨h0,h1,h2,h3⟩ := zipQuad_project (c 0) (c 1) (c 2) (c 3)
    ((hc 1).trans (hc 0).symm) ((hc 2).trans (hc 0).symm) ((hc 3).trans (hc 0).symm)
  change ((q.map Prod.fst).map Prod.fst) = c 0 at h0
  change ((q.map Prod.fst).map (fun q => q.2.1)) = c 1 at h1
  change ((q.map Prod.fst).map (fun q => q.2.2)) = c 2 at h2
  change (q.map Prod.snd) = c 3 at h3
  have hq : q.length = 12 := by
    have hl := congrArg List.length h3
    simpa only [List.length_map, hc 3] using hl
  have hp : threeBalls (q.map Prod.fst) =
      [inHammingBall (c 0) 8, inHammingBall (c 1) 7, inHammingBall (c 2) 6] := by
    simp only [threeBalls,h0,h1,h2]
  have hfour : fourthBall q = inHammingBall (c 3) 5 := by
    simp only [fourthBall,h3]
  have hsplit := HammingCover.h12_dense_split q hq
  rw [HammingCover.denseThree_eq_outside _ (by simpa only [List.length_map] using hq),
    HammingCover.denseFour_eq_outside _ hq, hp, hfour] at hsplit
  have hm4 : count (inHammingBall (c 3) 5) (words 12) ≤ 35313 := by
    rw [count_hamming_ball_12 _ (hc 3)]
    decide
  have htail := radius01234_capacity12 (c 8) (c 7) (c 6) (c 5) (c 4)
    (hc 8) (hc 7) (hc 6) (hc 5) (hc 4)
  apply nine_from_prefix_alternative (words 12)
    [inHammingBall (c 0) 8, inHammingBall (c 1) 7, inHammingBall (c 2) 6]
    [inHammingBall (c 4) 4, inHammingBall (c 5) 3, inHammingBall (c 6) 2,
      inHammingBall (c 7) 1, inHammingBall (c 8) 0]
    (inHammingBall (c 3) 5) hm4 (Nat.le_of_eq htail) hsplit
  intro w hw
  obtain ⟨⟨j,hj⟩,h⟩ := hcover w hw
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [over, inHammingBall]
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Nat.eq_zero_of_le_zero h))))))))

/-- The least number of rounds in the ternary twelve-dimensional Hamming
ball-cover characterization of graph burning is ten. -/
theorem ternaryHamming12_burningNumber_ten :
    HasHammingBurningCover 12 10 ∧
      ∀ k < 10, ¬ HasHammingBurningCover 12 k := by
  refine ⟨hamming12_has_ten,?_⟩
  intro k hk cover
  exact hamming12_no_nine (hammingBurning_mono 12 k 9 (by omega) cover)

end TernaryCover

#print axioms TernaryCover.ternaryHamming12_burningNumber_ten
