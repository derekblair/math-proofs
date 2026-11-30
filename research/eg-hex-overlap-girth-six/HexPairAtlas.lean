namespace OppositeHexAtlas
namespace Overlap
def firstRing : Face := [0,1,2,3,4,5]
def slots (i : Nat) : List Nat := firstRing ++ [6+i]
def faces : List Face :=
  (slots 0).flatMap fun a => (slots 1).flatMap fun b =>
  (slots 2).flatMap fun c => (slots 3).flatMap fun d =>
  (slots 4).flatMap fun e => (slots 5).map fun f => [a,b,c,d,e,f]

theorem mem_faces (q : Fin 6 → Nat) (h : ∀ i, q i∈slots i.val) :
    [q 0,q 1,q 2,q 3,q 4,q 5]∈faces := by
  exact List.mem_flatMap.mpr ⟨q 0,h 0,List.mem_flatMap.mpr
    ⟨q 1,h 1,List.mem_flatMap.mpr ⟨q 2,h 2,List.mem_flatMap.mpr
    ⟨q 3,h 3,List.mem_flatMap.mpr ⟨q 4,h 4,List.mem_map.mpr ⟨q 5,h 5,rfl⟩⟩⟩⟩⟩⟩

def gate (q : Face) : Bool :=
  let F := [firstRing,q]
  distinct q && distinct (F.flatMap fwed) &&
    (vs F).all (fun a => (neighbors (es F) a).length ≤ 3)

def cutoffs := [3,4,5]
def search (F : Chart) : Option Face :=
  cutoffs.findSome? fun n =>
    (vs F).findSome? fun root => searchAux (es F) root (n-1) root [root]
def witness (F : Chart) (p : Face) : Bool :=
  cutoffs.contains p.length && distinct p && (fed p).all (fun e => (es F).contains e)
def closes (F : Chart) : Bool :=
  match search F with
  | none => false
  | some p => witness F p

def badRows := faces.filter fun q => gate q && !properPair firstRing q
set_option maxRecDepth 100000 in
theorem checked : badRows.all (fun q => closes [firstRing,q]) = true := by native_decide

theorem numeric (q : Face) (hq : q∈faces) (hg : gate q = true) :
    properPair firstRing q = true ∨
    ∃ p, p.length∈cutoffs ∧ p.Nodup ∧ (∀ e∈fed p, e∈es [firstRing,q]) := by
  cases hp : properPair firstRing q
  · right
    have hm : q∈badRows := List.mem_filter.mpr ⟨hq, by simp [hp,hg]⟩
    have hc := List.all_eq_true.mp checked q hm
    unfold closes at hc
    cases hs : search [firstRing,q] with
    | none => simp [hs] at hc
    | some p =>
      simp only [hs,witness,Bool.and_eq_true,List.contains_iff_mem] at hc
      exact ⟨p,hc.1.1,distinct_reflect _ hc.1.2,fun e he => List.contains_iff_mem.mp (List.all_eq_true.mp hc.2 e he)⟩
  · exact .inl rfl
#print axioms numeric
end Overlap
end OppositeHexAtlas
