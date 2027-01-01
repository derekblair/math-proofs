import MathProofs.HasseJump.BagLeafTracePrices
import MathProofs.HasseJump.BagLeafTraceRoots

/-! # All local labelled witnesses from separate indexed profile lists

The input consists of local graph and interface data, a padding record,
priced masks, the two lists of incoming subtree records, and a priced
output alphabet. In particular the input contains no rule table, no
output transition table and no list of product states.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
open HasseTreedepth Param Interior

abbrev GraphData := (Arcs × Mask) × (Mask × Mask) × Mask × ℕ
abbrev Source := (GraphData × Item) × (List Priced × List Pin × List Pin) × List Seed

variable {n : ℕ}

def source (c : Config n) (s t : Target n) : Source :=
  ((((arcs c.graph,names c.localBag),(names c.first,names c.second),names c.outgoing,c.cap),
      item c s t blank),
    ((masks c.localBag).map (priced c),(slots s).map (pin s),(slots t).map (pin t)),
    (alphabet c).map (seed c (alphabet c)))

def restore (q : Source) : Bundle :=
  let G := q.1.1
  let L := q.2.1
  let H := q.2.2
  let D := build (prepare G.2.2.2 H)
  (((G.1,G.2.1,G.2.2,D),q.1.2),
    (L.1,L.1.map Prod.fst),L.2,H.map fun p => (p.2.1,p.2.2.1.1))

theorem restore_eq (c : Config n) (s t : Target n) :
    restore (source c s t) = bundle c s t := by
  simp only [restore,source,prepare_eq,build_eq,bundle,input,data,pieces,List.map_map,
    Function.comp_def,seed,header,priced]
  rfl

def machine (q : Source) := records (restore q)

theorem machine_iff (c : Config n) (s t : Target n) (w : Record) :
    w ∈ machine (source c s t) ↔
      ∃ v, (∃ L, v ∈ Interior.roots c L s t) ∧ record c s t v = w := by
  rw [machine,restore_eq,mem_records]

theorem machine_success (c : Config n) (s t : Target n) :
    machine (source c s t) ≠ [] ↔ ∃ L v, v ∈ Interior.roots c L s t := by
  rw [machine,restore_eq,records_iff]

set_option synthInstance.maxSize 1024

variable {M : CostModel}

theorem pts_restore : PTS M restore := by
  have G : PTS M fun q : Source => q.1.1 := PTS.fst.fst'
  have L : PTS M fun q : Source => q.2.1 := PTS.snd.fst'
  have H : PTS M fun q : Source => q.2.2 := PTS.snd.snd'
  have D := ((G.snd'.snd'.snd'.pair H).comp pts_prepare).comp pts_build
  have T := G.fst'.pair (G.snd'.fst'.pair (G.snd'.snd'.pair D))
  have out : PTS M fun q : Source => q.2.2.map fun p => (p.2.1,p.2.2.1.1) :=
    H.comp (PTS.map' (PTS.snd.fst'.pair PTS.snd.snd'.fst'.fst'))
  exact (T.pair PTS.fst.snd').pair
    ((L.fst'.pair (L.fst'.comp (PTS.map' PTS.fst))).pair (L.snd'.pair out))

theorem pts_machine : PTS M machine := pts_restore.comp pts_records

theorem machine_time (M : CostModel) :
    ∃ τ, M.Runs machine τ ∧ PolyIn τ csize := (pts_machine (M := M)).1

end HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
