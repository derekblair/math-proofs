import HasseStepGuard
import HasseAffineProgress

/-! Check only the keys named by one proposed path. Stop immediately
after its required bits except on a key with a failed pop. There the
remaining tape must also be empty. -/
namespace HasseCounting.Stack.Replay.Batch
open Actions

private def fitsKey (closed : Bool) : List Bool → Tape → Bool
  | [], v => if closed then (popOne v).1.isNone else true
  | b :: bs, v =>
    let p := popOne v
    p.1 == some b && fitsKey closed bs p.2

private theorem fits_key (closed : Bool) (bs : List Bool) (v : Tape) :
    fitsKey closed bs v = true ↔
      bitsAt 0 v = bs ++ (bitsAt 0 v).drop bs.length ∧
      (closed = true → (bitsAt 0 v).drop bs.length = []) := by
  induction bs generalizing v with
  | nil =>
    rw [fitsKey,(pop_one v).1]
    cases closed <;> cases bitsAt 0 v <;> simp
  | cons b bs ih =>
    simp only [fitsKey,Bool.and_eq_true,beq_iff_eq,ih,(pop_one v).1,(pop_one v).2]
    cases bitsAt 0 v with
    | nil => simp
    | cons c cs => simp [and_assoc]

variable {K L : Type} [DecidableEq K]

private theorem unmentioned (k : K) (ds : Path K) (h : k ∉ ds.map Prod.fst) :
    front ds k = [] := by
  induction ds with
  | nil => rfl
  | cons e ds ih =>
    obtain ⟨j,d⟩ := e
    simp only [List.map_cons,List.mem_cons,not_or] at h
    rw [front,ite_eq_right h.1,ih h.2]

def fitsPath (ds : Path K) (v : File K) : Bool :=
  (ds.map Prod.fst).all fun k =>
    fitsKey (decide ((k,0) ∈ ds)) (front ds k) (read k v)

theorem fits_path (ds : Path K) (v : File K) :
    fitsPath ds v = true ↔
      SplitAt (memory v 0) (front ds) (suffixes (memory v 0) ds) ∧
      ClearMisses ds (suffixes (memory v 0) ds) := by
  simp only [fitsPath,List.all_eq_true,fits_key,decide_eq_true_eq]
  constructor
  · intro h
    constructor
    · intro k
      by_cases key : k ∈ ds.map Prod.fst
      · exact (h k key).1
      · simp [suffixes,unmentioned k ds key]
    · intro k miss
      have key : k ∈ ds.map Prod.fst := List.mem_map.mpr ⟨(k,0),miss,rfl⟩
      exact (h k key).2 miss
  · rintro ⟨split,clear⟩ k _
    exact ⟨split k,clear k⟩

/-- Check branch consistency on the small file and prefix consistency
on the live one. No execution on the full source is needed. -/
def acceptsPath (c : Code K L) (v : File K) (ds : Path K) : Bool :=
  decide (actions c (front ds) = ds) && fitsPath ds v

theorem accepts_path (c : Code K L) (v : File K) (ds : Path K) :
    acceptsPath c v ds = true ↔ actions c (memory v 0) = ds := by
  rw [acceptsPath,Bool.and_eq_true,decide_eq_true_eq,fits_path]
  exact guarded_iff _ _ _

end HasseCounting.Stack.Replay.Batch
