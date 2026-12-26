import MathProofs.ATSPCore.TapeLayout

/-! Fill an indexed array in the stated port order. Each reader
returns one bit. During the next call, keep the bits already produced. -/
namespace ATSPCore.Tape
open Circuit Meter
variable {V I J : Type} {b n k m : ℕ}

noncomputable section
open scoped Classical
open Emit

def fill (f : J → Run Bool) : List J → Run (J → Bool)
  | [] => ⟨fun _ => false,1,1⟩
  | i::l => (f i).seq 1 fun x =>
    let z := fill f l
    ⟨fun j => if j = i then x else z.value j,z.ticks+1,z.peak+1⟩

def fillCap (n t : ℕ) := 1+n*(t+2)

theorem fill_ok {f : J → Run Bool} {g : J → Bool} (l : List J)
    (ok : ∀ i, (f i).value = g i ∧ (f i).ticks ≤ k ∧ (f i).peak ≤ k) :
    let r := fill f l
    (∀ i ∈ l, r.value i = g i) ∧ r.ticks ≤ fillCap l.length k ∧ r.peak ≤ fillCap l.length k := by
  induction l with
  | nil => simp [fill,fillCap]
  | cons i l ih =>
    obtain ⟨v,t,p⟩ := ih
    obtain ⟨e,u,a⟩ := ok i
    simp only [fill,Run.seq,List.length_cons,fillCap,Nat.succ_mul l.length] at *
    refine ⟨fun j hj => ?_,by omega,by omega⟩
    split
    next h => rw [h,e]
    next h => exact v j ((List.mem_cons.mp hj).resolve_left h)

set_option synthInstance.maxSize 256
variable [Fintype V] [Fintype I]
local notation "N₀" => Fintype.card V
local notation "A₀" => Fintype.card I

def collect (v : Emit.Order V) (a : Emit.Order I) (b : ℕ) (l : List Bool) :=
  fill (fun i : Inlet V I b => scan b (query i).1 (query i).2 (keys v a).items l) (inlets v a b).items

def readCap (n a b : ℕ) := fillCap (inletCount n a b) (scanCap (slots n a) b (slots n a))

omit [Fintype I] in
theorem project_port (d : Table V I) (h : Small d b) (i : Inlet V I b) :
    required (d (query i).1) (query i).2 =
      source (Table.job d h) (Table.S d) (Table.E d) (Table.D d) i := by
  apply Bool.eq_iff_iff.mpr
  rcases i with ((⟨u,v,j⟩|⟨(⟨u,i⟩|⟨i,v⟩),(_|j)⟩)|u|⟨u,v⟩|⟨u,v,j⟩) <;>
    simp [source,feed,query,required,fields,asEdge,asPrice,Table.S,vector,subsetOf,Table.job,Table.N,
      Table.w,Table.D,Table.E,field_correct]
  · exact decide_eq_true_iff.symm
  · exact Bool.eq_iff_iff.mpr (@decide_eq_true_iff (Table.E d u v) (Classical.propDecidable _)).symm
  exact decide_eq_true_iff.symm

theorem collect_ok (v : Emit.Order V) (a : Emit.Order I) (d : Table V I) (h : Small d b)
    (sz : (writeTable v a d).length ≤ b) :
    let r := collect v a b (writeTable v a d)
    r.value = source (Table.job d h) (Table.S d) (Table.E d) (Table.D d) ∧
      r.ticks ≤ readCap N₀ A₀ b ∧ r.peak ≤ readCap N₀ A₀ b := by
  have e (i : Inlet V I b) := scan_ok d (keys v a).items (query i).1
    ((keys v a).full _) sz _ (query_bound i)
  have h' (i : Inlet V I b) :
      let z := scan b (query i).1 (query i).2 (keys v a).items (writeTable v a d)
      z.value = source (Table.job d h) (Table.S d) (Table.E d) (Table.D d) i ∧
      z.ticks ≤ scanCap (slots N₀ A₀) b (slots N₀ A₀) ∧
      z.peak ≤ scanCap (slots N₀ A₀) b (slots N₀ A₀) := by
    have t := e i
    rw [Emit.Order.count,key_count] at t
    exact ⟨t.1.trans (project_port d h i),t.2⟩
  obtain ⟨r,x,y⟩ := fill_ok (inlets v a b).items h'
  rw [Emit.Order.count,in_count] at x y
  exact ⟨funext fun i => r i ((inlets v a b).full i),x,y⟩

end

end ATSPCore.Tape
