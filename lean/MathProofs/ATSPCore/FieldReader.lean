import MathProofs.ATSPCore.SignedField
import MathProofs.ATSPCore.OrderPorts

/-! A field is absent or starts with a presence and sign bit. Each low
bit follows a continuation one. A zero stops the payload. The parser returns
the unread suffix and spends one step per consumed bit on valid inputs. -/
namespace ATSPCore.Tape
open Circuit Meter
variable {V I J : Type} {b n k m : ℕ}

def stream : List Bool → List Bool
  | [] => [false]
  | h::t => true::h::stream t

def write : Field → List Bool
  | none => [false]
  | some x => true::x.signBit::stream x.low

def payload : List Bool → Run (List Bool × List Bool)
  | true::v::l =>
    let z := payload l
    ⟨(v::z.value.1,z.value.2),2+z.ticks,2+z.peak⟩
  | false::l => ⟨([],l),1,1⟩
  | _ => ⟨([],[]),1,1⟩

def read : List Bool → Run (Field × List Bool)
  | true::s::l =>
    let z := payload l
    ⟨(some ⟨s,z.value.1⟩,z.value.2),2+z.ticks,2+z.peak⟩
  | false::l => ⟨(none,l),1,1⟩
  | _ => ⟨(none,[]),1,1⟩

theorem payload_ok (l tail : List Bool) :
    payload (stream l ++ tail) = ⟨(l,tail),(stream l).length,(stream l).length⟩ := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [stream,List.cons_append,payload,ih,List.length_cons]; congr 1 <;> omega

theorem read_ok (d : Field) (tail : List Bool) :
    read (write d ++ tail) = ⟨(d,tail),(write d).length,(write d).length⟩ := by
  cases d with
  | none => rfl
  | some d =>
    simp only [write,List.cons_append,read,payload_ok,List.length_cons]
    congr 1 <;> omega

lemma field_length (d : Field) : 1 ≤ (write d).length ∧ fits (fieldValue d) (write d).length := by
  cases d with
  | none => exact ⟨le_rfl,safe_zero _⟩
  | some z =>
    have len (t : List Bool) : t.length ≤ (stream t).length := by
      induction t <;> simp [stream]; omega
    refine ⟨by simp [write],z.bounded ?_⟩
    simp only [write,List.length_cons]
    have := len z.low
    omega

def serialize (d : J → Field) (l : List J) := l.flatMap (fun i => write (d i))

lemma size_lower (d : J → Field) (l : List J) :
    l.length ≤ (serialize d l).length ∧ ∀ i ∈ l, (write (d i)).length ≤ (serialize d l).length := by
  induction l with
  | nil => simp [serialize]
  | cons j l ih =>
    have := (field_length (d j)).1
    simp only [serialize,List.flatMap_cons,List.length_append,List.length_cons] at *
    refine ⟨by omega,fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl|mem
    · exact Nat.le_add_right ..
    exact (ih.2 i mem).trans (Nat.le_add_left ..)

variable [DecidableEq J]

def parse : List J → List Bool → Run ((J → Field) × List Bool)
  | [], l => ⟨(fun _ => none,l),0,0⟩
  | i::is, l =>
    let h := read l
    let r := parse is h.value.2
    ⟨(fun j => if j = i then h.value.1 else r.value.1 j,r.value.2),
      h.ticks+r.ticks,h.peak+r.peak⟩

theorem parse_ok (d : J → Field) (l : List J) (tail : List Bool) :
    let r := parse l (serialize d l ++ tail)
    (∀ i ∈ l, r.value.1 i = d i) ∧ r.value.2 = tail ∧
    r.ticks = (serialize d l).length ∧ r.peak = (serialize d l).length := by
  induction l with
  | nil => simp [parse,serialize]
  | cons j l ih =>
    simp only [serialize,List.flatMap_cons,List.append_assoc,parse,read_ok,List.length_append] at *
    refine ⟨fun i hi => ?_,ih.2.1,by rw [ih.2.2.1],by rw [ih.2.2.2]⟩
    split
    next h => rw [h]
    next h => exact ih.1 i ((List.mem_cons.mp hi).resolve_left h)

theorem parse_all [Fintype J] (d : J → Field) (o : Emit.Order J) :
    let l := serialize d o.items
    parse o.items l = ⟨(d,[]),l.length,l.length⟩ := by
  have t := parse_ok d o.items []
  rw [List.append_nil] at t
  obtain ⟨e,h,u,v⟩ := t
  have r := funext fun i => e i (o.full i)
  have eq : (parse o.items (serialize d o.items)).value = (d,[]) := Prod.ext r h
  dsimp only
  generalize parse o.items (serialize d o.items) = z at eq u v ⊢
  cases z
  simp only at eq u v
  subst_vars
  rfl

end ATSPCore.Tape
