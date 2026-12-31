import URMPostorderGraphIndex

/-!
The physical prefix and suffix of setup meet one remaining planner
contract. Its input is the populated incident dictionary. Its output
contains the preorder file of the numbered tree but no reverse
script and neither trial clock. The serial pass produces the script.
-/
namespace URMBitRun.Graph.Index
open Trial Script Setup Clocks Width

variable {p w : Nat} {α : Type} {search : Planner (Aux α)} {u : α → Nat}
  {z : α} {x : Aux α} {call : Handler (Client (Data (Aux α)))}
  {good : Client (Data (Aux α)) → Prop}
  {act : Word → Client (Data (Aux α)) → Client (Data (Aux α))}
  {U L P T : Nat}

def used (u : α → Nat) := size (bits (cost u))
def boot (z : α) := blank (init z)

theorem execute (es : List (Row p w)) (tail : Word) (best : Keyed.Best)
    (branch : Keyed.Branch (width es) (key (width es+1)))
    (tables : Aux α → List Table × Table)
    (planning : Span (prep (Clocks.step (route search))) (Process.used (used u)) L
      (indexed es tail z) U (serial es tail (tree es) x))
    (service : Service call (used u) (total (width es+1)) P T good act)
    (hx : good (client tail (tree es) x)) (empty : tables x = ([],[]))
    (event : let b := width es+1
             let decode := Clocks.read w (width es) tables
             ∀ pre v post, rounds (total b) (tree es).nodes = pre ++ v::post →
              v.length = total b → ∀ y, good y → y = post.foldr act (client tail (tree es) x) →
              decode (act v y) =
                (jobs (Keyed.rules best branch)).event (key b) (proposal b) (value v) (decode y)) :
    let N := (packet es).length
    let b := width es+1
    let a := total b
    let D := (tree es).nodes
    let E := envelope N + tail.length
    let M := max (limit N tail.length (u z)) (max L (E + cost u x))
    ∃ n y, n ≤ 7*N + work N + U + E + 4 + D*cycle a + (D*2^a)*T ∧
      Run (run (boot z) (Clocks.step (route search)) call) (input es tail) n
        (.solve (Trial.start 0 a,y)) ∧
      Clocks.read w (width es) tables y =
        (([],[table (Keyed.rules best branch) (proposal b) (tree es)]),[]) ∧
      ∀ k s, Run (run (boot z) (Clocks.step (route search)) call) (input es tail) k s →
        k ≤ n ∧ Process.space (used u) s ≤ max M (D+a+2+P) + 2 := by
  intro N b a D E M
  let f := prep (Clocks.step (route search))
  let live := Process.used (used u)
  obtain ⟨i,le,r⟩ := populate search u z es tail
  have first := r.lift (g := f) (space := live) (limit := M) id
    (fun _ h => Nat.le_trans h (Nat.le_max_left _ _)) (fun _ _ e => e)
  have next := planning.lift (g := f) (space := live) (limit := M) id
    (fun _ h => Nat.le_trans h (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
    (fun _ _ e => e)
  obtain ⟨n,y,small,trace,result,peak⟩ :=
    launch es tail best branch tables (first.append next) service hx empty event
  obtain ⟨timeLe,installLe,serialLe⟩ := polynomial es tail.length (cost u x)
  refine ⟨n,y,?_,trace,result,fun k s h => ?_⟩
  · unfold E D a b N
    omega
  obtain ⟨early,room⟩ := peak k s h
  refine ⟨early,Nat.le_trans room ?_⟩
  have fixed : bits (cost u) (blank (init z)) = 19+u z := by
    simp only [bits,blank,cost,init,Dict.credit,Probe.start,Probe.cells,List.length_nil]
    omega
  rw [fixed]
  unfold M limit E D a b N
  omega

end URMBitRun.Graph.Index

#print axioms URMBitRun.Graph.Index.execute
