import MathProofs.HasseJump.BagLeafTraceDictionary

/-! # Constructing the output dictionary from one list of priced headers -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
open HasseTreedepth Param Interior Slack Finset

def allowed (a r : ℕ) :=
  (List.range (r+1)).filter fun i => decide (i ≤ a) || decide (r-a ≤ i)

theorem allowed_eq (a r : ℕ) : allowed a r = (loads a r).sort (· ≤ ·) := by
  have k : (allowed a r).toFinset = loads a r := by
    ext i
    simp only [allowed,List.mem_toFinset,List.mem_filter,List.mem_range,Bool.or_eq_true,
      decide_eq_true_eq,mem_loads,Nat.lt_succ_iff]
  have nd : (allowed a r).Nodup := List.nodup_range.filter _
  have order : (allowed a r).Pairwise (· ≤ ·) :=
    ((List.pairwise_lt_range (n := r+1)).imp (fun h => le_of_lt h)).filter _
  rw [← k,(List.toFinset_sort _ nd).mpr order]

abbrev Seed := ℕ × ℕ × Header

variable {n : ℕ}

def seed (c : Config n) (H : List (Head n)) (h : Head n) : Seed :=
  (c.price (mask h),tag H (some h),header H h)

def expand (K : ℕ) (p : Seed) : Spec :=
  let r := K - p.2.2.1.1.length
  ((p.1,r),(p.2.2.1.1,allowed p.1 r),p.2.1,p.2.2.2)

def absent : Branch := ((false,0),(([],0),(false,[0]),0,0))

def present (p : Seed) : Branch := ((true,p.2.1),p.2.2)

def prepare (K : ℕ) (L : List Seed) : Components :=
  (L.map (expand K),absent :: L.map present)

theorem expand_eq (c : Config n) (H : List (Head n)) (h : Head n) :
    expand c.cap (seed c H h) = spec c H h := by
  simp only [expand,seed,header,names_length,allowed_eq,spec,amounts]

theorem absent_eq (H : List (Head n)) : absent = branch H none := by
  simp [absent,branch,header,terms,tag_none,mask,names,form,Head.target]

theorem prepare_eq (c : Config n) (H : List (Head n)) :
    prepare c.cap (H.map (seed c H)) = components c H := by
  simp only [prepare,components,List.map_map,Function.comp_def,expand_eq,alternatives,
    List.map_cons,absent_eq H]
  rfl

variable {M : CostModel} {X : Type} [Code X] {a r : X → ℕ} {p : X → Seed}

theorem pts_allowed (u : PTS M a) (v : PTS M r) :
    PTS M fun z => allowed (a z) (r z) :=
  PTS.filter₂ (P := fun z i => decide (i ≤ a z) || decide (r z - a z ≤ i))
    (PTS.range' (v.add (PTS.const 1))) ((PTS.le' PTS.snd (pts_up u)).or'
      (PTS.le' (pts_up (v.sub u)) PTS.snd))

theorem pts_expand (k : PTS M a) (u : PTS M p) :
    PTS M fun z => expand (a z) (p z) := by
  have s := u.snd'.snd'.fst'.fst'
  have free := k.sub (PTS.length' s)
  exact (u.fst'.pair free).pair ((s.pair (pts_allowed u.fst' free)).pair
    (u.snd'.fst'.pair u.snd'.snd'.snd'))

theorem pts_present : PTS M present :=
  ((PTS.const true).pair PTS.snd.fst').pair PTS.snd.snd'

theorem pts_prepare : PTS M fun q : ℕ × List Seed => prepare q.1 q.2 :=
  (PTS.map₂ (F := fun (q : ℕ × List Seed) => expand q.1) PTS.snd
    (pts_expand PTS.fst.fst' PTS.snd)).pair (PTS.cons' (PTS.const absent)
      (PTS.snd.comp (PTS.map' pts_present)))

end HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
