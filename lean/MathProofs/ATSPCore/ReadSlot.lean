import MathProofs.ATSPCore.FieldReader
import MathProofs.ATSPCore.RowsOfBits

/-! Read one presence or payload bit from a sequential stream. Scan
keys by one-hot equality. A signed read beyond the end repeats the sign. -/
namespace ATSPCore.Tape
open Circuit Meter
variable {V I J : Type} {b n k m : ℕ}

def seek (s : Bool) : List Bool → ℕ → Run Bool
  | [], _ => ⟨s,1,1⟩
  | h::_, 0 => ⟨h,1,1⟩
  | _::l, i+1 => Run.pre 1 1 (seek s l i)

theorem seek_ok (s : Bool) (l : List Bool) (i : ℕ) :
    (seek s l i).value = l[i]?.getD s ∧
    (seek s l i).ticks ≤ i+1 ∧ (seek s l i).peak ≤ i+1 := by
  induction l generalizing i with
  | nil => simp [seek]
  | cons a l ih =>
    cases i with
    | zero => exact ⟨rfl,le_rfl,le_rfl⟩
    | succ i =>
      obtain ⟨v,t,p⟩ := ih i
      simp only [seek,Run.pre,List.getElem?_cons_succ,v]
      exact ⟨trivial,by omega,by omega⟩

def project : Field → Option ℕ → Run Bool
  | d, none => ⟨d.isSome,1,1⟩
  | none, some _ => ⟨false,1,1⟩
  | some z, some i => seek z.signBit z.low i

def required (d : Field) : Option ℕ → Bool
  | none => d.isSome
  | some i => fieldBit d i

lemma project_ok (d : Field) (i : Option ℕ) (hi : i.getD 0 ≤ b) :
    (project d i).value = required d i ∧
    (project d i).ticks ≤ b+1 ∧ (project d i).peak ≤ b+1 := by
  cases i with
  | none => exact ⟨rfl,by simp [project],by simp [project]⟩
  | some i =>
    cases d with
    | none => exact ⟨rfl,by simp [project],by simp [project]⟩
    | some z =>
      obtain ⟨v,t,p⟩ := seek_ok z.signBit z.low i
      exact ⟨v,t.trans (Nat.succ_le_succ hi),p.trans (Nat.succ_le_succ hi)⟩

noncomputable section
variable [Fintype J]
local notation "M" => Fintype.card J

def scan (b : ℕ) (q : J) (i : Option ℕ) : List J → List Bool → Run Bool
  | [], _ => ⟨false,1,1⟩
  | j::js, l =>
    (read l).seq (b+3) fun h =>
      (same j q).seq 1 fun hit =>
        Run.pre 1 1 (if hit then project h.1 i else scan b q i js h.2)

def scanCap (n b k : ℕ) := b+1+k*(4*n+2*b+7)

theorem scan_ok (d : J → Field) (l : List J) (q : J) (mem : q ∈ l)
    (sz : (serialize d l).length ≤ b) (i : Option ℕ) (hi : i.getD 0 ≤ b) :
    let r := scan b q i l (serialize d l)
    r.value = required (d q) i ∧ r.ticks ≤ scanCap M b l.length ∧ r.peak ≤ scanCap M b l.length := by
  induction l with
  | nil => simp at mem
  | cons j l ih =>
    have eq : serialize d (j::l) = write (d j) ++ serialize d l := by simp [serialize]
    rw [eq,List.length_append] at sz
    obtain ⟨v,t,p⟩ := same_ok j q
    have aux :
        let r := if (same j q).value then project (d j) i else scan b q i l (serialize d l)
        r.value = required (d q) i ∧ r.ticks ≤ scanCap M b l.length ∧ r.peak ≤ scanCap M b l.length := by
      dsimp only
      by_cases e : j = q
      · rw [ite_eq_left (v.mpr e),e]
        obtain ⟨a,u,r⟩ := project_ok (d q) i hi
        exact ⟨a,u.trans (Nat.le_add_right ..),r.trans (Nat.le_add_right ..)⟩
      rw [ite_eq_right (mt v.mp e)]
      exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm e)) (by omega)
    obtain ⟨a,u,r⟩ := aux
    simp only [eq,scan,read_ok,Run.seq,Run.pre]
    rw [List.length_cons,scanCap,Nat.succ_mul]
    unfold scanCap at u r
    exact ⟨a,by omega,by omega⟩

end

end ATSPCore.Tape
