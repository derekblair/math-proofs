import Std

namespace TokushigeFiveBlocks
abbrev Color := Fin 3
abbrev Type4 := Fin 4 → Color
abbrev Atom := Type4 × Color

def balanced (xs : List Atom) : Prop :=
  ∀ (i : Fin 4) (c : Color),
    xs.countP (fun z => decide (z.2-z.1 i=c)) = xs.length/3

instance (xs : List Atom) : Decidable (balanced xs) :=
  inferInstanceAs (Decidable (∀ (_ : Fin 4) (_ : Color), _))

def sign (flip : Bool) (x : Color) : Color := if flip then 0-x else x

def transform (π : Fin 4 → Fin 4) (flip : Bool) (δ : Type4) (z : Atom) : Atom :=
  ((fun i => sign flip (z.1 (π i)-z.1 (π 0)) + δ i), sign flip (z.2-z.1 (π 0)))

theorem diff_transport (flip : Bool) (w u v δ : Color) :
    sign flip (w-u) - (sign flip (v-u)+δ) = sign flip (w-v)-δ := by
  have h : ∀ (flip : Bool) (w u v δ : Color),
    sign flip (w-u) - (sign flip (v-u)+δ) = sign flip (w-v)-δ := by decide
  exact h flip w u v δ

theorem twist_iff (flip : Bool) (x δ c : Color) :
    sign flip x-δ=c ↔ x=sign flip (c+δ) := by
  have h : ∀ (flip : Bool) (x δ c : Color),
    sign flip x-δ=c ↔ x=sign flip (c+δ) := by decide
  exact h flip x δ c

theorem transform_balanced (π : Fin 4 → Fin 4) (flip : Bool) (δ : Type4)
    (xs : List Atom) (h : balanced xs) :
    balanced (xs.map (transform π flip δ)) := by
  intro i c
  rw [List.length_map,List.countP_map]
  rw [← h (π i) (sign flip (c+δ i))]
  apply List.countP_congr
  intro z _
  simp only [Function.comp_def,transform,diff_transport,decide_eq_true_eq,twist_iff]

theorem transform_zero (π : Fin 4 → Fin 4) (flip : Bool) (δ : Type4)
    (z : Atom) (h : δ 0=0) : (transform π flip δ z).1 0=0 := by
  simp only [transform,h,Fin.sub_self,Fin.add_zero]
  cases flip <;> decide

def relativeType (n : Nat) (i : Fin 4) : Color :=
  if i=0 then 0
  else if i=1 then Fin.ofNat 3 n
  else if i=2 then Fin.ofNat 3 (n/3)
  else Fin.ofNat 3 (n/9)

def maskVertices (m : Nat) : List Nat := (List.range 27).filter m.testBit

def block (m : Nat) (w : List Color) : List Atom :=
  (maskVertices m).zipWith (fun a c => (relativeType a,c)) w

def seedData : List (Nat × List Color) :=
  [(245,[0,1,0,2,1,2]),(5658,[0,1,2,2,1,0]),(6048,[0,1,2,1,0,2]),(6723,[0,2,1,0,1,2]),
   (7504,[0,1,2,1,0,2]),(7560,[0,2,1,1,0,2]),(263333,[0,2,1,0,2,1]),(2703617,[0,1,0,2,1,2])]

theorem seeds_valid : ∀ x ∈ seedData, balanced (block x.1 x.2) := by decide

#print axioms transform_balanced
#print axioms seeds_valid
end TokushigeFiveBlocks
namespace TokushigeFiveBlocks

/-- Each certificate token is dead-capacity (0), a fork (1), or one plus
the positive index of a listed forbidden block (2+). -/
def checkTape (edge : Nat → Option (List Nat)) :
    List Nat → Nat → List Nat → List Nat → Option (List Nat)
  | avail,k,_sel,0::ts => if avail.length < k then some ts else none
  | v::vs,k+1,sel,1::ts => do
    let ts' ← checkTape edge vs k (v::sel) ts
    checkTape edge vs (k+1) sel ts'
  | _,_,sel,(i+2)::ts => do
    let b ← edge i
    if b.all (fun v => sel.contains v) then some ts else none
  | _,_,_,_ => none

theorem checkTape_sound (edge : Nat → Option (List Nat))
    (avail sel picked tape rem : List Nat) (k : Nat)
    (ht : checkTape edge avail k sel tape = some rem)
    (hp : picked.Sublist avail) (hk : picked.length=k) :
    ∃ i b, edge i=some b ∧ ∀ v ∈ b, v ∈ picked ++ sel := by
  induction avail generalizing sel picked tape rem k with
  | nil =>
    cases tape with
    | nil => simp [checkTape] at ht
    | cons z zs =>
      cases z with
      | zero =>
        have h := List.Sublist.length_le hp
        simp [checkTape, show k=0 by simpa [hk] using h] at ht
      | succ z =>
        cases z with
        | zero => simp [checkTape] at ht
        | succ i =>
          simp only [checkTape] at ht
          cases e : edge i with
          | none => simp [e] at ht
          | some b =>
            have hb : b.all (fun v => sel.contains v)=true := by
              rw [e] at ht
              change (if b.all (fun v => sel.contains v) then some zs else none)=some rem at ht
              split at ht
              · assumption
              · contradiction
            exact ⟨i,b,e,fun x hx => List.mem_append.mpr (Or.inr (by
              have hh := List.all_eq_true.mp hb x hx
              simpa using hh))⟩
  | cons v vs ih =>
    cases tape with
    | nil => simp [checkTape] at ht
    | cons z zs =>
      cases z with
      | zero =>
        have h := List.Sublist.length_le hp
        have hn : ¬ vs.length+1<k := by simpa only [List.length_cons,hk] using Nat.not_lt_of_ge h
        simp [checkTape,hn] at ht
      | succ z =>
        cases z with
        | zero =>
          cases k with
          | zero => simp [checkTape] at ht
          | succ k =>
            simp only [checkTape] at ht
            cases hsub : checkTape edge vs k (v::sel) zs with
            | none => simp [hsub] at ht
            | some zs' =>
              have hex : checkTape edge vs (k+1) sel zs'=some rem := by simpa [hsub] using ht
              cases hp with
              | cons _ hp =>
                exact ih sel picked zs' rem (k+1) hex hp hk
              | cons_cons _ hp =>
                rename_i q
                have hlen : q.length=k := by simp only [List.length_cons,Nat.succ.injEq] at hk; exact hk
                obtain ⟨i,b,hi,hb⟩ := ih (v::sel) q zs zs' k hsub hp hlen
                exact ⟨i,b,hi,fun x hx => by
                  have hh := hb x hx
                  simp only [List.mem_append,List.mem_cons] at hh ⊢
                  exact hh.elim (fun hh => Or.inl (Or.inr hh)) (fun hh => hh.elim (fun e => Or.inl (Or.inl e)) Or.inr)⟩
        | succ i =>
          simp only [checkTape] at ht
          cases e : edge i with
          | none => simp [e] at ht
          | some b =>
            have hb : b.all (fun v => sel.contains v)=true := by
              rw [e] at ht
              change (if b.all (fun v => sel.contains v) then some zs else none)=some rem at ht
              split at ht
              · assumption
              · contradiction
            exact ⟨i,b,e,fun x hx => List.mem_append.mpr (Or.inr (by
              have hh := List.all_eq_true.mp hb x hx
              simpa using hh))⟩

#print axioms checkTape_sound
end TokushigeFiveBlocks
namespace TokushigeFiveBlocks

def nonzeroCodes : List Nat := (List.range 26).map (·+1)

private theorem count_eq_mem_bit (l : List Nat) (x : Nat) (h : l.Nodup) :
    l.count x = (if x ∈ l then 1 else 0) := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    by_cases hh : x=y
    · subst y
      simp [hn,ih ht]
    · have hn' : y≠x := Ne.symm hh
      simp [hh,hn',ih ht]

private theorem nodup_len_of_mem_iff (x y : List Nat) (hx : x.Nodup) (hy : y.Nodup)
    (h : ∀ t, t ∈ x ↔ t ∈ y) : x.length=y.length := by
  apply List.Perm.length_eq
  apply List.perm_iff_count.mpr
  intro t
  rw [count_eq_mem_bit x t hx,count_eq_mem_bit y t hy]
  simp [h t]

private theorem nonzeroCodes_mem (i : Nat) : i ∈ nonzeroCodes ↔ 0<i ∧ i<27 := by
  simp only [nonzeroCodes,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨a,ha,rfl⟩
    omega
  · rintro ⟨ha,hb⟩
    exact ⟨i-1, by omega, by omega⟩

private theorem nonzeroCodes_nodup : nonzeroCodes.Nodup := by
  unfold nonzeroCodes
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ List.nodup_range
  intro a b hab he
  exact hab (by omega)

 /-- Sound whole-domain reduction from an anchored finite tape. Only the checked
edge relation, not completeness of its roster, is required. -/
theorem anchored_support_block (edge : Nat → Option (List Nat)) (tape support : List Nat)
    (hcheck : checkTape edge nonzeroCodes 9 [0] tape=some [])
    (hn : support.Nodup) (h0 : 0 ∈ support) (hr : ∀ i ∈ support, i<27)
    (hsize : 10 ≤ support.length) :
    ∃ i b, edge i=some b ∧ ∀ x ∈ b, x ∈ support := by
  let u := nonzeroCodes.filter (fun x => support.contains x)
  have hu : u.Sublist nonzeroCodes := List.filter_sublist
  have hnu : u.Nodup := hu.nodup nonzeroCodes_nodup
  have hmem (x : Nat) : x ∈ u ↔ x ∈ support ∧ x ≠ 0 := by
    simp only [u,List.mem_filter,List.contains_iff_mem,nonzeroCodes_mem]
    constructor
    · intro h
      exact ⟨h.2, by omega⟩
    · intro h
      exact ⟨⟨by omega,hr x h.1⟩,h.1⟩
  have hn0 : (0::u).Nodup := List.nodup_cons.mpr ⟨fun h => (hmem 0).mp h |>.2 rfl,hnu⟩
  have hlen : (0::u).length=support.length := by
    apply nodup_len_of_mem_iff _ _ hn0 hn
    intro x
    rw [List.mem_cons,hmem]
    by_cases hx : x=0
    · subst x; simp [h0]
    · simp [hx]
  have h9 : 9≤u.length := by simp only [List.length_cons] at hlen; omega
  let picked := u.take 9
  have hp : picked.Sublist nonzeroCodes := (List.take_sublist 9 u).trans hu
  have hplen : picked.length=9 := by simp [picked,Nat.min_eq_left h9]
  obtain ⟨i,b,hi,hb⟩ := checkTape_sound edge nonzeroCodes [0] picked tape [] 9 hcheck hp hplen
  refine ⟨i,b,hi,?_⟩
  intro x hx
  rcases List.mem_append.mp (hb x hx) with h | h
  · exact (hmem x).mp ((List.take_sublist 9 u).subset h) |>.1
  · have he : x=0 := by simpa using h
    simpa [he] using h0

#print axioms anchored_support_block
end TokushigeFiveBlocks
namespace TokushigeFiveBlocks
def pilotRoster : List (Nat × List Color) := [(7, [2, 1, 0]), (56, [2, 1, 0]), (73, [2, 1, 0]), (146, [2, 1, 0]), (273, [2, 1, 0]), (3584, [2, 1, 0]), (5658, [1, 2, 0, 0, 2, 1]), (50176, [1, 0, 2]), (74752, [2, 1, 0]), (139776, [2, 1, 0]), (262657, [2, 1, 0]), (525314, [2, 1, 0]), (1049601, [2, 1, 0]), (4202512, [2, 1, 0]), (8396808, [2, 1, 0]), (18907657, [1, 0, 2, 0, 1, 2]), (33562626, [2, 1, 0]), (67117057, [2, 1, 0])]
def pilotEdge (i : Nat) : Option (List Nat) := (pilotRoster[i]?).map (fun e => maskVertices e.1)
def pilotSel : List Nat := [0, 1, 3, 4, 9, 10, 13, 15, 21]
def pilotAvail : List Nat := [2, 5, 6, 7, 8, 11, 12, 14, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26]
def pilotTape : List Nat := [1, 2, 1, 3, 1, 4, 1, 5, 1, 6, 1, 7, 1, 8, 1, 9, 1, 10, 1, 11, 1, 12, 1, 13, 1, 14, 1, 15, 1, 16, 1, 17, 1, 18, 1, 19, 0]
theorem pilot_sound_roster : ∀ x ∈ pilotRoster, balanced (block x.1 x.2) := by decide
theorem pilot_checked : checkTape pilotEdge pilotAvail 1 pilotSel pilotTape = some [] := by decide
theorem pilot_no_extension (i : Nat) (hi : i ∈ pilotAvail) :
    ∃ j b, pilotEdge j=some b ∧ ∀ x ∈ b, x ∈ i::pilotSel := by
  have hs : [i].Sublist pilotAvail := List.singleton_sublist.mpr hi
  exact checkTape_sound _ _ _ [i] _ [] 1 pilot_checked hs rfl
#print axioms pilot_no_extension
end TokushigeFiveBlocks
namespace TokushigeFiveBlocks

def codeShift (back : Bool) (a x : Nat) : Nat :=
  let f := fun j : Fin 4 =>
    if back then relativeType x j + relativeType a j else relativeType x j - relativeType a j
  (f 1).val + 3*(f 2).val + 9*(f 3).val

theorem codeShift_bound (back : Bool) (a x : Nat) : codeShift back a x < 27 := by
  unfold codeShift
  let f := fun j : Fin 4 =>
    if back then relativeType x j + relativeType a j else relativeType x j - relativeType a j
  change (f 1).val + 3*(f 2).val + 9*(f 3).val < 27
  have h₁ := (f 1).isLt
  have h₂ := (f 2).isLt
  have h₃ := (f 3).isLt
  omega

theorem codeShift_center (a : Nat) : codeShift false a a=0 := by
  simp [codeShift,Fin.sub_self]

theorem codeShift_cancel (a x : Nat) (ha : a<27) (hx : x<27) :
    codeShift true a (codeShift false a x)=x := by
  have h : ∀ a x : Fin 27, codeShift true a.val (codeShift false a.val x.val)=x.val := by decide
  exact h ⟨a,ha⟩ ⟨x,hx⟩

theorem codeShift_transport (a x : Nat) (ha : a<27) (hx : x<27) (i : Fin 4) :
    relativeType (codeShift true a x) i = relativeType x i + relativeType a i := by
  have h : ∀ (a x : Fin 27) (i : Fin 4),
      relativeType (codeShift true a.val x.val) i = relativeType x.val i + relativeType a.val i := by decide
  exact h ⟨a,ha⟩ ⟨x,hx⟩ i

/-- Any arbitrary ten-type support reduces to the anchored tape domain.
Witness color assignments translate back by transform_balanced with identity row order. -/
theorem translated_support_block (edge : Nat → Option (List Nat)) (tape support : List Nat)
    (hcheck : checkTape edge nonzeroCodes 9 [0] tape=some [])
    (hn : support.Nodup) (hr : ∀ i ∈ support, i<27) (hsize : 10≤support.length) :
    ∃ a ∈ support, ∃ i b, edge i=some b ∧
      (∀ x ∈ b, x<27) ∧ (∀ x ∈ b, codeShift true a x ∈ support) := by
  cases support with
  | nil => simp at hsize
  | cons a s =>
    let sup := a::s
    let u := sup.map (codeShift false a)
    have ha : a∈sup := by simp [sup]
    have hla : a<27 := hr a ha
    have hu0 : 0∈u := List.mem_map.mpr ⟨a,ha,codeShift_center a⟩
    have hun : u.Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ hn
      intro x y hx hy hneq he
      apply hneq
      have hc := congrArg (codeShift true a) he
      rwa [codeShift_cancel a x hla (hr x hx),codeShift_cancel a y hla (hr y hy)] at hc
    have huLen : 10≤u.length := by simpa [u,sup] using hsize
    have hur (v : Nat) (h : v∈u) : v<27 := by
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      exact codeShift_bound _ _ _
    obtain ⟨i,b,hi,hb⟩ := anchored_support_block edge tape u hcheck hun hu0 hur huLen
    refine ⟨a,ha,i,b,hi,fun x hx => hur x (hb x hx),?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (hb x hx)
    simpa only [codeShift_cancel a y hla (hr y hy)] using hy

#print axioms translated_support_block
end TokushigeFiveBlocks
