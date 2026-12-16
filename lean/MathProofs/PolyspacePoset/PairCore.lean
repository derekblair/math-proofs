import MathProofs.PolyspacePoset.BlockWork

/-! Take all original pairs as the U core. Only a pair--pair link
uses the stronger four-label discount. -/
namespace PolyspacePoset.Volume
open Finset
variable {α : Type}

def paired (us : List (Component α)) := us.filter isPair
def singles (us : List (Component α)) := us.filter (fun u => !isPair u)

theorem paired_perm (us : List (Component α)) : (paired us ++ singles us).Perm us := by
  induction us with
  | nil => exact .nil
  | cons c cs ih =>
    cases c with
    | single a =>
      have e : paired (.single a :: cs) = paired cs := rfl
      rw [e]
      exact List.perm_middle.trans (.cons _ ih)
    | pair a b => exact .cons _ ih

theorem pair_counts (us : List (Component α)) :
    mass (paired us) = 2*pairs us ∧ pairs (singles us) = 0 := by
  induction us with
  | nil => simp [mass,paired,singles,pairs]
  | cons c cs ih =>
    cases c with
    | single a => exact ih
    | pair a b =>
      refine ⟨?_,ih.2⟩
      change 2+mass (paired cs) = 2*(pairs cs+1)
      omega

theorem pairs_append (us vs : List (Component α)) : pairs (us++vs) = pairs us + pairs vs := by
  have a := (lengths us).1
  have b := (lengths vs).1
  have c := (lengths (us++vs)).1
  rw [List.flatMap_append,List.length_append,List.length_append] at c
  omega

def coreLabels (us : List (Component α)) := (paired us).flatMap members

theorem core_append (us vs : List (Component α)) :
    coreLabels (us++vs) = coreLabels us ++ coreLabels vs := by
  simp [coreLabels,paired]

variable [DecidableEq α] [PartialOrder α] [DecidableLT α]

theorem joined_pairs {a b c d : α} (h : a < b) (k : c < d) (hn : [a,b,c,d].Nodup)
    (edge : cross comparable (.pair a b) (.pair c d) = true) :
    Block {a,b,c,d} (124/315) := by
  obtain ⟨x,hx,y,hy,e⟩ := cross_witness edge
  simp only [members,List.mem_cons,List.not_mem_nil,or_false] at hx hy
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · rw [insert_comm x b]
    exact path_block (.inr h) e (.inl k) (by simp; grind)
  · rw [insert_comm x b,show ({c,y} : Finset α) = {y,c} by ext; simp [or_comm]]
    exact path_block (.inr h) e (.inr k) (by simp; grind)
  · exact path_block (.inl h) e (.inl k) (by simp; grind)
  · rw [show ({c,y} : Finset α) = {y,c} by ext; simp [or_comm]]
    exact path_block (.inl h) e (.inr k) (by simp; grind)

theorem group_block (g : Group α) (valid : SoundGroup g)
    (hn : (coreLabels (members g)).Nodup) :
    Block (coreLabels (members g)).toFinset
      ((2/3)^pairs (members g)*(31/35)^doubleLinks [g]) := by
  have u {a b : α} (e : Component.pair a b ∈ members g) : a < b := valid.2 _ e
  cases g with
  | single a =>
    cases a with
    | single => exact (by simpa [coreLabels,paired,List.filter_cons,members,isPair,pairs,doubleLinks] using
        (Block.nil (α := α)))
    | pair x y =>
      have e := pair_block (u (a := x) (b := y) (by simp [members]))
      simpa [coreLabels,paired,List.filter_cons,members,isPair,pairs,doubleLinks] using e
  | pair a b =>
    cases a <;> cases b
    · simpa [coreLabels,paired,List.filter_cons,members,isPair,pairs,doubleLinks] using (Block.nil (α := α))
    · rename_i x y z
      simpa [coreLabels,paired,List.filter_cons,members,isPair,pairs,doubleLinks] using
        pair_block (u (a := y) (b := z) (by simp [members]))
    · rename_i x y z
      simpa [coreLabels,paired,List.filter_cons,members,isPair,pairs,doubleLinks] using
        pair_block (u (a := x) (b := y) (by simp [members]))
    · rename_i a b c d
      have e := joined_pairs (u (a := a) (b := b) (by simp [members]))
        (u (a := c) (b := d) (by simp [members])) hn valid.1
      norm_num [coreLabels,paired,List.filter_cons,members,isPair,pairs,doubleLinks] at e ⊢
      exact e

theorem all_blocks (cs : List (Group α)) (valid : ∀ g ∈ cs, SoundGroup g)
    (hn : (coreLabels (cs.flatMap members)).Nodup) :
    Block (coreLabels (cs.flatMap members)).toFinset
      ((2/3)^pairs (cs.flatMap members)*(31/35)^doubleLinks cs) := by
  induction cs with
  | nil => simpa [coreLabels,paired,pairs,doubleLinks] using (Block.nil (α := α))
  | cons c cs ih =>
    rw [List.flatMap_cons,core_append] at hn ⊢
    obtain ⟨l,r,d⟩ := block_split hn
    have k := (group_block c (valid c (List.mem_cons_self ..)) l).merge
      (ih (fun g h => valid g (List.mem_cons_of_mem _ h)) r) d
    have e : doubleLinks (c::cs) = doubleLinks [c]+doubleLinks cs := by
      cases c <;> simp [doubleLinks,Nat.add_comm]
    rw [List.toFinset_append,pairs_append,e,pow_add,pow_add,mul_mul_mul_comm]
    exact k

end PolyspacePoset.Volume
