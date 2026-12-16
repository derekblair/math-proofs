import Std

namespace SixPortFullTrace

def fixed : List (Nat × Nat) := [(0,1),(2,3),(4,5),(6,7),(8,9)]
def optional : List (Nat × Nat) := [(1,2),(3,4),(5,6),(7,8),(0,3),(2,7),(6,9)]
def ports : List (Nat × Nat) := [(1,10),(4,10),(0,11),(9,13),(8,14),(5,14)]
def strip : List (Nat × Nat) := [(10,11),(10,12),(11,12),(11,13),(12,13),(12,14),(13,14)]
def maskEdges (E : List (Nat × Nat)) (m : Nat) : List (Nat × Nat) :=
  (E.zipIdx.filter (fun e => m.testBit e.2)).map Prod.fst
def exterior (m : Nat) : List (Nat × Nat) := fixed ++ maskEdges optional m
def deg (E : List (Nat × Nat)) (v : Nat) : Nat :=
  (E.filter (fun e => decide (e.1 = v ∨ e.2 = v))).length
def terminals : List Nat := ports.map Prod.fst
def validExt (m : Nat) : Bool :=
  (List.range 10).all fun v =>
    if terminals.contains v then decide (deg (exterior m) v = 1 ∨ deg (exterior m) v = 2)
    else decide (deg (exterior m) v = 2)

def casesList : List Nat := [15,29,38,52,75,89,98,112]
def full (m k : Nat) : List (Nat × Nat) :=
  exterior m ++ maskEdges strip k ++ ports.filter (fun e => decide (deg (exterior m) e.1 = 1))
def degreeTwo (E : List (Nat × Nat)) : Bool :=
  (List.range 15).all (fun v => decide (deg E v = 2))
def adj (E : List (Nat × Nat)) (u v : Nat) : Bool := E.contains (u,v) || E.contains (v,u)
def expand (E : List (Nat × Nat)) (S : List Nat) : List Nat :=
  (List.range 15).filter (fun v => S.contains v || S.any (fun w => adj E w v))
def reach (E : List (Nat × Nat)) : Nat → List Nat
  | 0 => [0]
  | n+1 => expand E (reach E n)
def connected (E : List (Nat × Nat)) : Bool := decide ((reach E 14).length = 15)
def passes (m k : Nat) : Bool := degreeTwo (full m k) && connected (full m k)
def onlyQ (m : Nat) : Prop := ∀ k : Fin 128,
  passes m k = true → m = 15 ∧ k.val = 99

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem exterior_cases : ∀ m : Fin 128,
    validExt m = true ↔ m.val ∈ casesList := by decide

theorem mask_15 : onlyQ 15 := by unfold onlyQ; decide
theorem mask_29 : onlyQ 29 := by unfold onlyQ; decide
theorem mask_38 : onlyQ 38 := by unfold onlyQ; decide
theorem mask_52 : onlyQ 52 := by unfold onlyQ; decide
theorem mask_75 : onlyQ 75 := by unfold onlyQ; decide
theorem mask_89 : onlyQ 89 := by unfold onlyQ; decide
theorem mask_98 : onlyQ 98 := by unfold onlyQ; decide
theorem mask_112 : onlyQ 112 := by unfold onlyQ; decide

theorem unique_macro (m k : Fin 128) (hv : validExt m = true) (h : passes m k = true) :
    m.val = 15 ∧ k.val = 99 := by
  have hm := (exterior_cases m).mp hv
  simp [casesList] at hm
  rcases hm with hm | hm | hm | hm | hm | hm | hm | hm
  · rw [hm] at h
    simpa only [hm] using mask_15 k h
  · rw [hm] at h
    simpa only [hm] using mask_29 k h
  · rw [hm] at h
    simpa only [hm] using mask_38 k h
  · rw [hm] at h
    simpa only [hm] using mask_52 k h
  · rw [hm] at h
    simpa only [hm] using mask_75 k h
  · rw [hm] at h
    simpa only [hm] using mask_89 k h
  · rw [hm] at h
    simpa only [hm] using mask_98 k h
  · rw [hm] at h
    simpa only [hm] using mask_112 k h

theorem unique_exists : validExt 15 = true ∧ passes 15 99 = true := by decide

def q : List Nat := List.range 10
def r₁ : List Nat := [1,0,3,2,7,6,9,8]
def r₂ : List Nat := [4,5]
def walk (E : List (Nat × Nat)) : List Nat → Bool
  | u::v::xs => adj E u v && walk E (v::xs)
  | _ => true
theorem planted : walk (exterior 15) q = true ∧
    walk (exterior 112) r₁ = true ∧ walk (exterior 112) r₂ = true ∧
    (r₁ ++ r₂).Nodup ∧ (r₁ ++ r₂).length = 10 := by decide

def host : List (Nat × Nat) := [(1,2),(3,4),(5,6),(7,8),(0,3),(2,7),(6,9),(10,12),(10,13),(10,14),(11,12),(11,13),(11,14),(12,14),(13,14),(0,10),(0,11),(1,12),(1,13),(15,17),(15,18),(15,19),(16,17),(16,18),(16,19),(17,19),(18,19),(2,15),(2,16),(3,17),(3,18),(20,22),(20,23),(20,24),(21,22),(21,23),(21,24),(22,24),(23,24),(4,20),(4,21),(5,22),(5,23),(25,27),(25,28),(25,29),(26,27),(26,28),(26,29),(27,29),(28,29),(6,25),(6,26),(7,27),(7,28),(30,32),(30,33),(30,34),(31,32),(31,33),(31,34),(32,34),(33,34),(8,30),(8,31),(9,32),(9,33),(35,36),(35,37),(36,37),(36,38),(37,38),(37,39),(38,39),(1,35),(4,35),(0,36),(9,38),(8,39),(5,39)]
def normEdge (u v : Nat) : Nat × Nat := (min u v,max u v)
def hostNorm : List (Nat × Nat) := host.map (fun e => normEdge e.1 e.2)
def rootPaths : List (List (List Nat)) := [[[0,10,12,1],[0,11,13,1],[0,36,35,1],[0,3,17,15,2,1]],[[0,3,17,15,2],[0,10,12,1,2],[0,36,37,39,8,7,2],[0,11,13,1,35,4,3,18,16,2]],[[0,3],[0,36,35,4,3],[0,10,12,1,2,15,17,3],[0,11,13,1,35,37,39,8,7,2,16,18,3]],[[0,3,4],[0,36,35,4],[0,10,12,1,35,37,39,5,22,20,4],[0,11,13,1,2,7,27,25,6,5,23,21,4]],[[0,36,37,39,5],[0,3,4,20,22,5],[0,10,12,1,35,4,21,23,5],[0,11,13,1,2,7,27,25,6,5]],[[0,36,38,9,6],[0,3,4,20,22,5,6],[0,10,12,1,2,7,27,25,6],[0,11,13,1,35,37,39,8,7,28,26,6]],[[0,10,12,1,2,7],[0,36,37,39,8,7],[0,3,4,20,22,5,6,25,27,7],[0,11,13,1,35,36,38,9,6,26,28,7]],[[0,36,37,39,8],[0,10,12,1,2,7,8],[0,3,4,20,22,5,6,9,32,30,8],[0,11,13,1,35,36,38,9,33,31,8]],[[0,36,38,9],[0,3,4,20,22,5,6,9],[0,10,12,1,2,7,8,30,32,9],[0,11,13,1,35,37,39,8,31,33,9]],[[0,10],[0,11,12,10],[0,36,35,1,13,10],[0,3,17,15,2,1,12,14,10]],[[0,11],[0,10,12,11],[0,36,35,1,13,11],[0,3,17,15,2,1,12,14,11]],[[0,10,12],[0,11,12],[0,36,35,1,12],[0,3,17,15,2,1,13,14,12]],[[0,10,13],[0,11,13],[0,36,35,1,13],[0,3,17,15,2,1,12,14,13]],[[0,10,14],[0,11,14],[0,36,35,1,12,14],[0,3,17,15,2,1,13,14]],[[0,3,17,15],[0,10,12,1,2,15],[0,36,35,4,3,18,15],[0,11,13,1,35,37,39,8,7,2,16,19,15]],[[0,3,17,16],[0,10,12,1,2,16],[0,36,35,4,3,18,16],[0,11,13,1,35,37,39,8,7,2,15,19,16]],[[0,3,17],[0,10,12,1,2,15,17],[0,36,35,4,3,18,16,17],[0,11,13,1,35,37,39,8,7,2,16,19,17]],[[0,3,18],[0,10,12,1,2,15,18],[0,36,35,4,3,17,16,18],[0,11,13,1,35,37,39,8,7,2,16,19,18]],[[0,3,17,19],[0,10,12,1,2,15,19],[0,36,35,4,3,18,19],[0,11,13,1,35,37,39,8,7,2,16,19]],[[0,3,4,20],[0,36,35,4,21,22,20],[0,10,12,1,35,37,39,5,23,20],[0,11,13,1,2,7,27,25,6,5,22,24,20]],[[0,3,4,21],[0,36,35,4,20,22,21],[0,10,12,1,35,37,39,5,23,21],[0,11,13,1,2,7,27,25,6,5,22,24,21]],[[0,3,4,20,22],[0,36,35,4,21,22],[0,10,12,1,35,37,39,5,22],[0,11,13,1,2,7,27,25,6,5,23,24,22]],[[0,3,4,20,23],[0,36,35,4,21,23],[0,10,12,1,35,37,39,5,23],[0,11,13,1,2,7,27,25,6,5,22,24,23]],[[0,3,4,20,24],[0,36,35,4,21,24],[0,10,12,1,35,37,39,5,22,24],[0,11,13,1,2,7,27,25,6,5,23,24]],[[0,36,38,9,6,25],[0,10,12,1,2,7,27,25],[0,3,4,20,22,5,6,26,29,25],[0,11,13,1,35,37,39,8,7,28,25]],[[0,36,38,9,6,26],[0,10,12,1,2,7,27,26],[0,3,4,20,22,5,6,25,29,26],[0,11,13,1,35,37,39,8,7,28,26]],[[0,10,12,1,2,7,27],[0,36,38,9,6,25,27],[0,3,4,20,22,5,6,26,27],[0,11,13,1,35,37,39,8,7,28,29,27]],[[0,10,12,1,2,7,28],[0,36,38,9,6,25,28],[0,3,4,20,22,5,6,26,28],[0,11,13,1,35,37,39,8,7,27,29,28]],[[0,36,38,9,6,25,29],[0,10,12,1,2,7,27,29],[0,3,4,20,22,5,6,26,29],[0,11,13,1,35,37,39,8,7,28,29]],[[0,36,37,39,8,30],[0,3,4,20,22,5,6,9,32,30],[0,10,12,1,2,7,8,31,33,30],[0,11,13,1,35,36,38,9,33,34,30]],[[0,36,37,39,8,31],[0,3,4,20,22,5,6,9,32,31],[0,10,12,1,2,7,8,30,33,31],[0,11,13,1,35,36,38,9,33,34,31]],[[0,36,38,9,32],[0,10,12,1,2,7,8,30,32],[0,11,13,1,35,37,39,8,31,32],[0,3,4,20,22,5,6,9,33,34,32]],[[0,36,38,9,33],[0,10,12,1,2,7,8,30,33],[0,11,13,1,35,37,39,8,31,33],[0,3,4,20,22,5,6,9,32,34,33]],[[0,36,38,9,32,34],[0,10,12,1,2,7,8,30,34],[0,3,4,20,22,5,6,9,33,34],[0,11,13,1,35,37,39,8,31,34]],[[0,36,35],[0,3,4,35],[0,10,12,1,35],[0,11,13,1,2,7,8,39,37,35]],[[0,36],[0,3,4,35,36],[0,10,12,1,35,37,36],[0,11,13,1,2,7,8,39,38,36]],[[0,36,37],[0,3,4,35,37],[0,10,12,1,35,36,38,37],[0,11,13,1,2,7,8,39,37]],[[0,36,38],[0,10,12,1,35,37,38],[0,3,4,20,22,5,6,9,38],[0,11,13,1,2,7,8,39,38]],[[0,36,37,39],[0,3,4,20,22,5,39],[0,10,12,1,2,7,8,39],[0,11,13,1,35,36,38,39]]]
def pathEdges : List Nat → List (Nat × Nat)
  | u::v::xs => normEdge u v :: pathEdges (v::xs)
  | _ => []
def rootCertificate (t : Nat) (ps : List (List Nat)) : Bool :=
  decide (ps.length = 4) &&
  ps.all (fun p => decide (p.head? = some 0 ∧ p.getLast? = some t ∧ p.Nodup) &&
    (pathEdges p).all (fun e => hostNorm.contains e)) &&
  decide ((ps.flatMap pathEdges).Nodup)
theorem host_quartic :
    host.length = 80 ∧ hostNorm.Nodup ∧
    (∀ v : Fin 40, deg host v = 4) ∧
    host.all (fun e => decide (e.1 < 40 ∧ e.2 < 40 ∧ e.1 ≠ e.2)) = true := by decide
theorem roots : ∀ i : Fin 39,
    rootCertificate (i.val+1) (rootPaths[i.val]!) = true := by decide
#print axioms exterior_cases
#print axioms unique_macro
#print axioms unique_exists
#print axioms planted
#print axioms host_quartic
#print axioms roots

def extQ : List Nat := [0,10,13,11,14,12,1,2,15,18,16,19,17,3,4,20,23,21,24,22,5,6,25,28,26,29,27,7,8,30,33,31,34,32,9]
def extR₁ : List Nat := [1,12,14,11,13,10,0,3,17,19,16,18,15,2,7,27,29,26,28,25,6,9,32,34,31,33,30,8]
def extR₂ : List Nat := [4,20,23,21,24,22,5]
def cycleQ : List Nat := [0,10,13,11,14,12,1,2,15,18,16,19,17,3,4,20,23,21,24,22,5,6,25,28,26,29,27,7,8,30,33,31,34,32,9,38,39,37,35,36]
def alternate : List Nat := [0,10,13,14,11,12,1,2,15,18,16,19,17,3,4,20,23,21,24,22,5,6,25,28,26,29,27,7,8,30,33,31,34,32,9,38,39,37,35,36]
def hostWalk (p : List Nat) : Bool :=
  (pathEdges p).all (fun e => hostNorm.contains e)
def hostCycle (p : List Nat) : Bool :=
  hostWalk p && hostNorm.contains (normEdge (p.getLast!) (p.head!)) &&
  decide (p.Nodup ∧ p.length = 40 ∧ ∀ v : Fin 40, v.val ∈ p)
theorem literal_witnesses :
    hostWalk extQ = true ∧ extQ.Nodup ∧ extQ.length = 35 ∧
    extQ.head? = some 0 ∧ extQ.getLast? = some 9 ∧
    hostWalk extR₁ = true ∧ hostWalk extR₂ = true ∧
    (extR₁ ++ extR₂).Nodup ∧ (extR₁ ++ extR₂).length = 35 ∧
    (∀ v : Fin 35, v.val ∈ extQ ∧ v.val ∈ extR₁ ++ extR₂) ∧
    extR₁.head? = some 1 ∧ extR₁.getLast? = some 8 ∧
    extR₂.head? = some 4 ∧ extR₂.getLast? = some 5 ∧
    hostCycle cycleQ = true ∧ hostCycle alternate = true ∧
    (pathEdges (cycleQ ++ [0])).contains (11,13) = true ∧
    (pathEdges (alternate ++ [0])).contains (11,13) = false := by decide

def localEdges : List (Nat × Nat) :=
  [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,4),(3,4)]
def localWords : List (List Nat) :=
  [0,1].flatMap fun a =>
  (List.range 5).flatMap fun b =>
  (List.range 5).flatMap fun c =>
  (List.range 5).flatMap fun d =>
  [2,3].map fun e => [a,b,c,d,e]
def localGood (p : List Nat) : Bool := decide p.Nodup && walk localEdges p

theorem local_count : (localWords.filter localGood).length = 12 := by decide
theorem host_arithmetic : (12 : Nat)^5 = 248832 := by decide
#print axioms literal_witnesses
#print axioms local_count
#print axioms host_arithmetic
end SixPortFullTrace
