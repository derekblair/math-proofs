import URMPostorderTrialLookup

/-!
Take ownership of the proposal stack and zero flag before the gate
drains the two addresses. The trial word need never be split or tested
again. The payload of the ticket is the original low field, even on a
miss in one or both operand tables.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.OfferTicket
open Trial

inductive State where
  | reading (s : Lookup.Pair)
  | issued (s : Lookup.Pair) (proposal : Word) (zero : Bool)

def cells : State → Nat
  | .reading s => Lookup.store s + 2
  | .issued s p _ => Lookup.store s + p.length + 2

def work : Worker State
  | (f,.reading s) => match Lookup.route (f,s) with
    | some (g,t) => some (g,.reading t)
    | none => some ({f with proposal := []},.issued s f.proposal f.close)
  | (_,.issued ..) => none

def answer (xs ys : List Word) (f : Fields) :=
  State.issued (Lookup.result xs ys f) f.proposal f.close

theorem call (j h : Nat) (xs ys : List Word) (w : Word)
    (len : w.length = j+(j+h)) :
    let a := j+(j+h)
    cells (answer xs ys (Fields.read j h w)) ≤ a+Lookup.space xs ys+2 ∧
    ∃ n, n ≤ 2*a+4+2*j+Lookup.time xs j+Lookup.time ys j ∧
      Call (Gate.dispatch work) (Gate.size cells) (a+(2*a+3+(Lookup.space xs ys+2)))
        (w,Gate.ready j h,.reading (Lookup.tables xs ys)) n
        (w,Gate.ready j h,answer xs ys (Fields.read j h w)) := by
  intro a
  let f := Fields.read j h w
  have fit : Fields.Fits j h f := Fields.read_fit len
  have bw : f.bits = j+(j+h) := by unfold Fields.bits; rw [fit.1,fit.2.1,fit.2.2]; omega
  obtain ⟨l,r,k,hl,hr,le,run,done⟩ := Lookup.operands xs ys f
  rw [bw] at run
  let cap := j+(j+h)+(Lookup.space xs ys+2)
  let last := ({f with left := l,right := r,proposal := []},answer xs ys f)
  have path := run.lift (g := work) (space := Gate.need cells) (limit := cap)
    (fun z => (z.1,State.reading z.2))
    (by intro z hz; simp only [Gate.need,cells,cap] at hz ⊢; omega)
    (by
      rintro ⟨g,s⟩ ⟨b,t⟩ eq
      simp only [work,eq])
  have room := path.bound path.run (Nat.le_refl _)
  have pass := path.append (u := last) (m := 1)
    (.next room (by simp only [work,done,last,answer])
      (.stop (by
        simp only [last,Gate.need,answer,cells,Fields.bits,List.length_nil] at room ⊢
        omega)))
  have size : cells (.reading (Lookup.tables xs ys)) ≤ Lookup.space xs ys+2 := by
    simp only [cells,Lookup.store,Lookup.tables,Lookup.cells,Lookup.start,List.length_nil,
      Lookup.space]; omega
  have action := Gate.call len size pass (by rfl)
  rw [fit.2.2,fit.2.1] at le
  have final := pass.bound pass.run (Nat.le_refl _)
  change Gate.need cells last ≤ cap at final
  refine ⟨?_,_,?_,action⟩
  · change cells (answer xs ys f) ≤ _
    simp only [last,Gate.need,cap] at final
    unfold a; omega
  simp only [Fields.bits,List.length_nil,hl,hr,fit.2.1,fit.2.2,a]
  omega

end URMBitRun.Graph.OfferTicket

#print axioms URMBitRun.Graph.OfferTicket.work
#print axioms URMBitRun.Graph.OfferTicket.call
