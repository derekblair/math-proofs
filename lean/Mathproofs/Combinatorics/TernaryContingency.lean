import Mathproofs.Combinatorics.HammingBurningCoverMass
import Mathproofs.Combinatorics.TernaryPairConvolutionCover

namespace TernaryContingency
open TernaryCover

abbrev Symbol := Digit
abbrev Word := List Symbol
abbrev Rows := Symbol → Word

def tally (s : Symbol) (w : Word) : Nat := count (fun x => decide (x=s)) w

def row (s : Symbol) : Word → Word → Word
  | c::cs, x::xs => if c=s then x::row s cs xs else row s cs xs
  | _, _ => []

def table (c w : Word) (s d : Symbol) : Nat := tally d (row s c w)

def pairMass (f : Symbol → Symbol → Nat) : Word → Word → Nat
  | c::cs, w::ws => f c w + pairMass f cs ws
  | _, _ => 0

def wordMass (f : Symbol → Nat) : Word → Nat
  | [] => 0
  | x::xs => f x + wordMass f xs

theorem symbol_mass (f : Symbol → Nat) (w : Word) :
    wordMass f w = tally .a w * f .a + tally .b w * f .b + tally .c w * f .c := by
  induction w with
  | nil => simp [wordMass,tally,count]
  | cons x xs ih =>
    cases x <;> simp [wordMass,tally,count,bit] at ⊢ <;>
      simp [tally] at ih <;>
      rw [ih] <;> simp only [Nat.add_mul,Nat.one_mul] <;> omega

theorem pair_mass_rows (f : Symbol → Symbol → Nat) (c w : Word) :
    pairMass f c w =
      wordMass (f .a) (row .a c w) + wordMass (f .b) (row .b c w) +
        wordMass (f .c) (row .c c w) := by
  induction c generalizing w with
  | nil => rfl
  | cons x xs ih =>
    cases w with
    | nil => rfl
    | cons y ys =>
      have h := ih ys
      cases x <;> simp [pairMass,row,wordMass] <;> omega

/-- Exact pushforward of any local pair weight through the nine cells.
No balance hypothesis is required. -/
theorem pair_mass_table (f : Symbol → Symbol → Nat) (c w : Word) :
    pairMass f c w =
      (table c w .a .a * f .a .a + table c w .a .b * f .a .b +
        table c w .a .c * f .a .c) +
      (table c w .b .a * f .b .a + table c w .b .b * f .b .b +
        table c w .b .c * f .b .c) +
      (table c w .c .a * f .c .a + table c w .c .b * f .c .b +
        table c w .c .c * f .c .c) := by
  rw [pair_mass_rows, symbol_mass, symbol_mass, symbol_mass]
  rfl

theorem row_length (s : Symbol) (c w : Word) (h : c.length = w.length) :
    (row s c w).length = tally s c := by
  induction c generalizing w with
  | nil => rfl
  | cons x xs ih =>
    cases w with
    | nil => simp at h
    | cons y ys =>
      have he : xs.length=ys.length := by simpa using h
      have hr := ih ys he
      unfold tally at hr
      by_cases hx : x=s <;> simp [tally,count,row,hx,bit,hr,Nat.add_comm]

theorem wordMass_tally (d : Symbol) (w : Word) :
    wordMass (fun x => bit (decide (x=d))) w = tally d w := by
  induction w with
  | nil => rfl
  | cons x xs ih => simpa [tally,wordMass,count] using congrArg (bit (decide (x=d)) + ·) ih

theorem pairMass_column (c w : Word) (d : Symbol) (h : c.length=w.length) :
    pairMass (fun _ x => bit (decide (x=d))) c w = tally d w := by
  induction c generalizing w with
  | nil =>
    have hw : w=[] := List.eq_nil_of_length_eq_zero h.symm
    subst w; rfl
  | cons x xs ih =>
    cases w with
    | nil => simp at h
    | cons y ys =>
      have he : xs.length=ys.length := by simpa using h
      exact congrArg (bit (decide (y=d)) + ·) (ih ys he)

/-- Tested-word total for each color is the column marginal of the table.
Hence any balanced tested-color bands can be imposed on these sums. -/
theorem tested_color_marginal (c w : Word) (d : Symbol) (h : c.length=w.length) :
    tally d w = table c w .a d + table c w .b d + table c w .c d := by
  rw [← pairMass_column c w d h, pair_mass_rows]
  simp [table,wordMass_tally]

def diff (c x : Symbol) : Symbol :=
  match c,x with
  | .a,.a | .b,.b | .c,.c => .a
  | .a,.b | .b,.c | .c,.a => .b
  | _,_ => .c

def symCode : Symbol → Nat
  | .a => 0
  | .b => 1
  | .c => 2

theorem diff_code (c x : Symbol) :
    symCode (diff c x) = (symCode x + 3 - symCode c)%3 := by
  cases c <;> cases x <;> rfl

def differenceWord : Word → Word → Word
  | c::cs, w::ws => diff c w :: differenceWord cs ws
  | _, _ => []

theorem difference_mass (c w : Word) (s : Symbol) :
    tally s (differenceWord c w) = pairMass (fun a b => bit (decide (diff a b=s))) c w := by
  induction c generalizing w with
  | nil => rfl
  | cons x xs ih =>
    cases w with
    | nil => rfl
    | cons y ys =>
      exact congrArg (bit (decide (diff x y=s)) + ·) (ih ys)

/-- These are exactly the three cyclic diagonals of the table for
difference tested color minus center color (modulo 3). -/
theorem joint_difference_colors (c w : Word) :
    tally .a (differenceWord c w) = table c w .a .a + table c w .b .b + table c w .c .c ∧
    tally .b (differenceWord c w) = table c w .a .b + table c w .b .c + table c w .c .a ∧
    tally .c (differenceWord c w) = table c w .a .c + table c w .b .a + table c w .c .b := by
  constructor
  · rw [difference_mass,pair_mass_table]
    simp [diff,bit]
  · constructor
    · rw [difference_mass,pair_mass_table]
      simp [diff,bit]
    · rw [difference_mass,pair_mass_table]
      simp [diff,bit]

def pop (rs : Rows) (s : Symbol) : Rows := fun p =>
  if p=s then (rs p).tail else rs p

def weave : Word → Rows → Word
  | [], _ => []
  | s::ss, rs => (rs s).headD .a :: weave ss (pop rs s)

theorem pop_rows_cons (s x : Symbol) (c w : Word) :
    pop (fun p => row p (s::c) (x::w)) s = fun p => row p c w := by
  funext p
  by_cases h : p=s
  · subst p; simp [pop,row]
  · simp [pop,row,h,Ne.symm h]

/-- Splitting the tested word by center-symbol positions and weaving
the resulting rows reconstructs the original word. -/
theorem weave_split (c w : Word) (h : c.length=w.length) :
    weave c (fun p => row p c w) = w := by
  induction c generalizing w with
  | nil =>
    have hw : w=[] := List.eq_nil_of_length_eq_zero h.symm
    subst w; rfl
  | cons s ss ih =>
    cases w with
    | nil => simp at h
    | cons x xs =>
      have he : ss.length=xs.length := by simpa using h
      rw [weave, pop_rows_cons, ih xs he]
      simp [row]


theorem weave_length (c : Word) (rs : Rows) : (weave c rs).length = c.length := by
  induction c generalizing rs with
  | nil => rfl
  | cons s ss ih => simp [weave,ih]

theorem pop_length (s : Symbol) (c : Word) (rs : Rows)
    (h : ∀ p, (rs p).length = tally p (s::c)) (p : Symbol) :
    (pop rs s p).length = tally p c := by
  have hp := h p
  by_cases he : p=s
  · subst p
    simp [pop,List.length_tail]
    have hh : (rs s).length = 1 + tally s c := by simpa [tally,count,bit] using hp
    rw [hh]
    omega
  · simpa [pop,he,tally,count,bit,Ne.symm he] using hp

/-- Conversely every triple of row words of the prescribed lengths is
the split of its unique interleaving. -/
theorem split_weave (c : Word) (rs : Rows)
    (h : ∀ p, (rs p).length = tally p c) (p : Symbol) :
    row p c (weave c rs) = rs p := by
  induction c generalizing rs with
  | nil => exact (List.eq_nil_of_length_eq_zero (h p)).symm
  | cons s ss ih =>
    rw [weave,row]
    have hh := ih (pop rs s) (pop_length s ss rs h)
    rw [hh]
    by_cases he : p=s
    · subst p
      have hs : 0 < (rs s).length := by
        rw [h s]; simp [tally,count,bit]; omega
      have hl : (rs s).headD .a :: (rs s).tail = rs s := by
        cases hw : rs s with
        | nil => simp [hw] at hs
        | cons x xs => rfl
      simpa [pop] using hl
    · simp [pop,he,Ne.symm he]

theorem table_weave (c : Word) (rs : Rows)
    (h : ∀ p, (rs p).length = tally p c) (p d : Symbol) :
    table c (weave c rs) p d = tally d (rs p) := by
  unfold table
  rw [split_weave c rs h p]

#print axioms split_weave
#print axioms table_weave

#print axioms row_length
#print axioms tested_color_marginal
#print axioms joint_difference_colors
#print axioms weave_split
end TernaryContingency

namespace TernaryContingency
open TernaryCover
universe u v

theorem mem_words_iff_length (w : Word) (n : Nat) :
    w ∈ words n ↔ w.length=n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons x xs => cases x <;> simp [words,ih]

theorem map_nodup_on {α : Type u} {β : Type v} (xs : List α) (f : α → β)
    (hn : xs.Nodup)
    (hi : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a=b) :
    (xs.map f).Nodup := by
  unfold List.Nodup at hn ⊢
  rw [List.pairwise_map]
  exact hn.imp_of_mem (fun ha hb hne he => hne (hi _ ha _ hb he))

theorem words_nodup_contingency (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    unfold words
    have h (d : Symbol) : ((words n).map (d::·)).Nodup :=
      map_nodup_on _ _ ih (fun _ _ _ _ he => (List.cons.inj he).2)
    simp only [List.nodup_append]
    refine ⟨⟨h .a,h .b,?_⟩,h .c,?_⟩
    · intro a ha b hb
      simp only [List.mem_map] at ha hb
      rcases ha with ⟨_,_,rfl⟩
      rcases hb with ⟨_,_,rfl⟩
      simp
    · intro a ha b hb
      simp only [List.mem_append,List.mem_map] at ha hb
      rcases hb with ⟨_,_,rfl⟩
      rcases ha with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> simp

def productWords {α : Type u} {β : Type v} (xs : List α) (ys : List β) :
    List (α × β) := xs.flatMap (fun x => ys.map (fun y => (x,y)))

theorem mem_productWords {α : Type u} {β : Type v} (xs : List α) (ys : List β)
    (a : α) (b : β) :
    (a,b) ∈ productWords xs ys ↔ a ∈ xs ∧ b ∈ ys := by
  simp [productWords,List.mem_flatMap,List.mem_map]

theorem productWords_nodup {α : Type u} {β : Type v} (xs : List α) (ys : List β)
    (hx : xs.Nodup) (hy : ys.Nodup) : (productWords xs ys).Nodup := by
  unfold productWords List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro a ha
    exact map_nodup_on _ _ hy (fun _ _ _ _ he => congrArg Prod.snd he)
  · exact hx.imp (by
      intro a b hab x hx y hy he
      rcases List.mem_map.mp hx with ⟨_,_,rfl⟩
      rcases List.mem_map.mp hy with ⟨_,_,rfl⟩
      exact hab (congrArg Prod.fst he))

abbrev RowTriple := Word × Word × Word

def getRows (t : RowTriple) : Rows
  | .a => t.1
  | .b => t.2.1
  | .c => t.2.2

def rowRoster (c : Word) : List RowTriple :=
  productWords (words (tally .a c)) (productWords (words (tally .b c)) (words (tally .c c)))

theorem mem_rowRoster (c : Word) (r : RowTriple) :
    r ∈ rowRoster c ↔ ∀ p, (getRows r p).length = tally p c := by
  rcases r with ⟨a,b,d⟩
  unfold rowRoster
  rw [mem_productWords,mem_productWords,
    mem_words_iff_length,mem_words_iff_length,mem_words_iff_length]
  constructor
  · rintro ⟨ha,hb,hc⟩ p
    cases p <;> assumption
  · intro h
    exact ⟨h .a,h .b,h .c⟩

def wovenRoster (c : Word) : List Word := (rowRoster c).map (fun r => weave c (getRows r))

theorem wovenRoster_nodup (c : Word) : (wovenRoster c).Nodup := by
  unfold wovenRoster
  apply map_nodup_on
  · exact productWords_nodup _ _ (words_nodup_contingency _)
      (productWords_nodup _ _ (words_nodup_contingency _) (words_nodup_contingency _))
  · intro x hx y hy he
    have h (p : Symbol) : getRows x p = getRows y p := by
      rw [← split_weave c (getRows x) ((mem_rowRoster c x).mp hx) p,
        ← split_weave c (getRows y) ((mem_rowRoster c y).mp hy) p, he]
    exact Prod.ext (h .a) (Prod.ext (h .b) (h .c))

theorem wovenRoster_perm (c : Word) : (wovenRoster c).Perm (words c.length) := by
  apply (List.perm_ext_iff_of_nodup (wovenRoster_nodup c) (words_nodup_contingency _)).mpr
  intro w
  rw [mem_words_iff_length]
  constructor
  · intro hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
    exact weave_length _ _
  · intro hw
    let r : RowTriple := (row .a c w,row .b c w,row .c c w)
    change w ∈ (rowRoster c).map (fun r => weave c (getRows r))
    refine List.mem_map.mpr ⟨r, (mem_rowRoster c r).mpr ?_, ?_⟩
    · intro p
      cases p <;> exact row_length _ c w hw.symm
    · have h : getRows r = (fun p => row p c w) := by funext p; cases p <;> rfl
      rw [h,weave_split c w hw.symm]

theorem count_perm_local {α : Type u} (predicate : α → Bool) {a b : List α}
    (h : a.Perm b) : count predicate a = count predicate b := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [count,ih]
  | swap x y xs => simp only [count]; omega
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Exact counting over the three independent row-word lists, for any
predicate on the reconstructed full tested word. -/
theorem count_by_independent_rows (c : Word) (predicate : Word → Bool) :
    count predicate (words c.length) =
    count (fun rs => predicate (weave c (getRows rs))) (rowRoster c) := by
  have h := count_perm_local predicate (wovenRoster_perm c)
  unfold wovenRoster at h
  rw [count_map] at h
  exact h.symm

#print axioms wovenRoster_perm
#print axioms count_by_independent_rows
end TernaryContingency

namespace TernaryContingency
open TernaryCover
universe u v

abbrev ColorCounts := Nat × Nat × Nat
abbrev CellCounts := ColorCounts × ColorCounts × ColorCounts

def wordCounts (w : Word) : ColorCounts := (tally .a w,tally .b w,tally .c w)
def cellCounts (c w : Word) : CellCounts :=
  (wordCounts (row .a c w),wordCounts (row .b c w),wordCounts (row .c c w))

theorem weighted_productWords {α : Type u} {β : Type v} (xs : List α) (ys : List β)
    (w : α × β → Nat) :
    ExactPairConvolution.weighted w (productWords xs ys) =
      ExactPairConvolution.weighted (fun a => ExactPairConvolution.weighted (fun b => w (a,b)) ys) xs := by
  unfold productWords
  rw [ExactPairConvolution.weighted_flatMap]
  simp [ExactPairConvolution.weighted_map,Function.comp_def]

/-- This executable sum ranges over distinct local histogram bins, not
over full words. Its three nested dots multiply the three independent
row multiplicities for every accepted cell table. -/
def tableProducts (c : Word) (event : CellCounts → Bool) : Nat :=
  let h (p : Symbol) := ExactPairConvolution.histogram ((words (tally p c)).map wordCounts)
  ExactPairConvolution.dot (h .a) (fun a =>
    ExactPairConvolution.dot (h .b) (fun b =>
      ExactPairConvolution.dot (h .c) (fun d => bit (event (a,b,d)))))

theorem count_contingency_event (c : Word) (event : CellCounts → Bool) :
    count (fun w => event (cellCounts c w)) (words c.length) = tableProducts c event := by
  rw [count_by_independent_rows,ExactPairConvolution.cover_count_eq]
  unfold ExactPairConvolution.count
  have hh (r : RowTriple) (hr : r ∈ rowRoster c) :
      cellCounts c (weave c (getRows r)) =
        (wordCounts r.1,wordCounts r.2.1,wordCounts r.2.2) := by
    have hlen := (mem_rowRoster c r).mp hr
    unfold cellCounts
    rw [split_weave c _ hlen .a,split_weave c _ hlen .b,split_weave c _ hlen .c]
    rfl
  rw [ExactPairConvolution.weighted_congr _
      (fun r : RowTriple => bit (event (wordCounts r.1,wordCounts r.2.1,wordCounts r.2.2))) _ (by
        intro r hr
        simp only [Function.comp_apply,hh r hr]
        rfl)]
  simp only [rowRoster,weighted_productWords,tableProducts,ExactPairConvolution.dot_histogram,
    ExactPairConvolution.weighted_map,Function.comp_apply]
  rfl

#print axioms count_contingency_event

def columnCounts (m : CellCounts) : ColorCounts :=
  (m.1.1 + m.2.1.1 + m.2.2.1,
   m.1.2.1 + m.2.1.2.1 + m.2.2.2.1,
   m.1.2.2 + m.2.1.2.2 + m.2.2.2.2)

def cyclicCounts (m : CellCounts) : ColorCounts :=
  (m.1.1 + m.2.1.2.1 + m.2.2.2.2,
   m.1.2.1 + m.2.1.2.2 + m.2.2.1,
   m.1.2.2 + m.2.1.1 + m.2.2.2.1)

theorem columns_eq_wordCounts (c w : Word) (h : c.length=w.length) :
    columnCounts (cellCounts c w) = wordCounts w :=
  (Prod.ext (tested_color_marginal c w .a h)
    (Prod.ext (tested_color_marginal c w .b h) (tested_color_marginal c w .c h))).symm

theorem cyclic_eq_differenceWordCounts (c w : Word) :
    cyclicCounts (cellCounts c w) = wordCounts (differenceWord c w) := by
  obtain ⟨h₀,h₁,h₂⟩ := joint_difference_colors c w
  exact (Prod.ext h₀ (Prod.ext h₁ h₂)).symm

/-- Simultaneously constrain absolute tested-symbol totals and relative
difference colors by any joint event, including balanced column bands. -/
theorem count_balanced_difference_event (c : Word) (event : ColorCounts → ColorCounts → Bool) :
    count (fun w => event (wordCounts w) (wordCounts (differenceWord c w))) (words c.length) =
      tableProducts c (fun m => event (columnCounts m) (cyclicCounts m)) := by
  rw [← count_contingency_event]
  simp only [ExactPairConvolution.cover_count_eq, ExactPairConvolution.count]
  apply ExactPairConvolution.weighted_congr
  intro w hw
  have hl := (mem_words_iff_length w c.length).mp hw
  simp only [Function.comp_apply,columns_eq_wordCounts c w hl.symm,cyclic_eq_differenceWordCounts]

#print axioms count_balanced_difference_event

end TernaryContingency
