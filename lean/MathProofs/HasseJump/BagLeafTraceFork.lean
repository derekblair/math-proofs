import MathProofs.HasseJump.BagLeafTraceMachine
import MathProofs.HasseJump.BagLeafWeaveGuide

/-! # All pairs of incoming offers at one guide fork

The two child lists are supplied separately. Keep a head number, the
union of the three root bags, and the corresponding local record for
every success. The two lists and the alphabet can contain repetitions
of the same target. This step does not recurse on the guide.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
open HasseTreedepth Param Interior Slack Finset Guide

abbrev Child := Mask × List Pin
abbrev Site := (GraphData × Item) × List Priced × List Seed
abbrev Batch := Site × List Child × List Child
abbrev Result := (ℕ × Mask) × Record

variable {n : ℕ}

def child (x : Offer n) : Child := (names x.2,(slots x.1).map (pin x.1))

def siteData (c : Config n) : Site :=
  ((((arcs c.graph,names c.localBag),(names c.first,names c.second),names c.outgoing,c.cap),
      item c (.tip ∅ 0) (.tip ∅ 0) blank),
    (masks c.localBag).map (priced c),(alphabet c).map (seed c (alphabet c)))

def batch (c : Config n) (L R : List (Offer n)) : Batch := (siteData c,L.map child,R.map child)

def pairData (d : Site) (x y : Child) : Source := (d.1,(d.2.1,x.2,y.2),d.2.2)

def result (x y : Child) (w : Record) : Result :=
  ((w.1.2.2.1,(x.1 ++ w.1.1.1.1) ++ y.1),w)

def process (d : Site) (x y : Child) :=
  (machine (pairData d x y)).map (result x y)

def combine (q : Batch) :=
  q.2.1.flatMap fun x => q.2.2.flatMap fun y => process q.1 x y

def Reports (c : Config n) (w : Result) (o : Offer n) : Prop :=
  (∃ h ∈ alphabet c, tag (alphabet c) (some h) = w.1.1 ∧ h.target = o.1) ∧ Lists w.1.2 o.2

theorem pairData_eq (c : Config n) (x y : Offer n) :
    pairData (siteData c) (child x) (child y) = source c x.1 y.1 := rfl

theorem lists_unique {s : Mask} {A B : Area n} (a : Lists s A) (b : Lists s B) : A = B :=
  (a.agree b).mp ((a.agree a).mpr rfl)

theorem reports_iff (c : Config n) (x y : Offer n) (v : Cell n)
    (m : v ∈ Interior.roots c (Edit.compact c x.1 y.1) x.1 y.1) (o : Offer n) :
    Reports c (result (child x) (child y) (record c x.1 y.1 v)) o ↔
      (v.out.target,(x.2 ∪ v.bag) ∪ y.2) = o := by
  have key := (mem_filter.mp m).1
  have k : v ∈ Edit.compact c x.1 y.1 := List.mem_toFinset.mp
    (contained (system c (Edit.compact c x.1 y.1)) _ key)
  have namesOK := ((lists_names x.2).append (lists_names v.bag)).append (lists_names y.2)
  constructor
  · rintro ⟨⟨h,mh,eq,a⟩,b⟩
    have e : some h = some v.out := (List.idxOf_inj (alt_mem mh)).mp eq
    obtain rfl := Option.some.inj e
    exact Prod.ext a (lists_unique namesOK b)
  rintro rfl
  exact ⟨⟨_,(listed k).out,rfl,rfl⟩,namesOK⟩

theorem process_iff (c : Config n) (x y o : Offer n) :
    (∃ w ∈ process (siteData c) (child x) (child y), Reports c w o) ↔
      o ∈ Weave.pass Edit.compact c x y := by
  rw [Weave.pass,mem_image,process,pairData_eq]
  constructor
  · rintro ⟨w,m,p⟩
    obtain ⟨u,k,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,h,rfl⟩ := (machine_iff _ _ _ _).mp k
    have hv := Edit.mem_solve.mpr h
    exact ⟨v,hv,(reports_iff c x y v hv o).mp p⟩
  rintro ⟨v,h,rfl⟩
  exact ⟨_,List.mem_map.mpr ⟨_,(machine_iff _ _ _ _).mpr ⟨v,Edit.mem_solve.mp h,rfl⟩,rfl⟩,
    (reports_iff c x y v h _).mpr rfl⟩

theorem combine_iff (c : Config n) (L R : List (Offer n)) (o : Offer n) :
    (∃ w ∈ combine (batch c L R), Reports c w o) ↔
      ∃ x ∈ L, ∃ y ∈ R, o ∈ Weave.pass Edit.compact c x y := by
  simp only [combine,batch,List.flatMap_map,List.mem_flatMap,← process_iff]
  constructor
  · rintro ⟨w,⟨x,l,y,r,m⟩,a⟩
    exact ⟨x,l,y,r,w,m,a⟩
  rintro ⟨x,l,y,r,w,m,a⟩
  exact ⟨w,⟨x,l,y,r,m⟩,a⟩

theorem fork_iff (G : Fin n → Fin n → Bool) (k : ℕ) (rate : Prices n)
    (P U : Area n) (l r : GuideTree n) (L R : List (Offer n))
    (a : L.toFinset = Weave.records G k rate Edit.compact l U)
    (b : R.toFinset = Weave.records G k rate Edit.compact r U) (o : Offer n) :
    let c := site G k rate P U l r
    (∃ w ∈ combine (batch c L R), Reports c w o) ↔
      o ∈ Weave.records G k rate Edit.compact (.fork U l r) P := by
  simp only [combine_iff,Weave.records,← a,← b,mem_biUnion,List.mem_toFinset]

set_option synthInstance.maxSize 1024

variable {M : CostModel}

theorem pts_process : PTS M fun q : Site × Child × Child => process q.1 q.2.1 q.2.2 := by
  have d : PTS M fun q : Site × Child × Child => pairData q.1 q.2.1 q.2.2 :=
    PTS.fst.fst'.pair ((PTS.fst.snd'.fst'.pair (PTS.snd.fst'.snd'.pair PTS.snd.snd'.snd')).pair
      PTS.fst.snd'.snd')
  exact PTS.map₂ (F := fun (q : Site × Child × Child) => result q.2.1 q.2.2) (d.comp pts_machine)
    ((PTS.snd.fst'.snd'.snd'.fst'.pair
      (PTS.append' (PTS.append' PTS.fst.snd'.fst'.fst' PTS.snd.fst'.fst'.fst'.fst')
        PTS.fst.snd'.snd'.fst')).pair PTS.snd)

theorem pts_combine : PTS M combine :=
  PTS.flatMap₂ (F := fun (q : Batch) x => q.2.2.flatMap fun y => process q.1 x y)
    PTS.snd.fst' (PTS.flatMap₂ (F := fun (z : Batch × Child) => process z.1.1 z.2)
      PTS.fst.snd'.snd' ((PTS.fst.fst'.fst'.pair (PTS.fst.snd'.pair PTS.snd)).comp pts_process))

theorem combine_time (M : CostModel) :
    ∃ τ, M.Runs combine τ ∧ PolyIn τ csize := (pts_combine (M := M)).1

end HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
