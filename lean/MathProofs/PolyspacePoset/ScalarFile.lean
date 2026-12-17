import MathProofs.PolyspacePoset.BoardIO

/-! Files indexed by an integer. Both Pascal rows and the output
histogram use this representation. -/
namespace PolyspacePoset.Store
open Machine Serial

variable {n a i j k t : ℕ} {m : Memory} {xs : File n ℕ} {g : ℕ → Line n} {f : ℕ → Segment}

def scalarBits (n k : ℕ) := (k+1)*stride n (Machine.field n)
def scalarImage (k : ℕ) (xs : File n ℕ) := padded n (Machine.field n) k (fieldBits n) xs
def scalarCode (n k l : ℕ) (f : ℕ → Segment) :=
  fileCode n (Machine.field n) k (fieldBits n) f (List.range l)
def scalarQuery (n i k j : ℕ) := queryCode n i (Machine.field n) k (fieldBits n j)

def Scalar (k : ℕ) (xs : File n ℕ) :=
  xs.length ≤ k ∧ ∀ z ∈ xs, z.1 < k

theorem scalar_collect {l : ℕ} (h : l ≤ k) (g : ℕ → Line n) :
    Scalar k (collect (List.range l) g).out := by
  constructor
  · rwa [collect_size,List.length_range]
  · intro z hz
    simp only [collect,List.map_map,List.mem_map,List.mem_range,Function.comp_apply] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    exact hx.trans_le h

theorem scalar_write {l : ℕ} (h : l ≤ k) (s : k ≤ Machine.field n)
    (r : ∀ j < l, Gives m a (f j) (g j).out t) :
    Builds m a (scalarCode n k l f) (scalarImage k (collect (List.range l) g).out)
      (fileFee n (Machine.field n) k t) :=
  file_written (by rwa [List.length_range])
    (fun _ hj => field_size (((List.mem_range.mp hj).le.trans h).trans s))
    (fun _ hj => r _ (List.mem_range.mp hj))

theorem scalar_read (valid : Scalar k xs) (s : k ≤ Machine.field n)
    (h : Holds m i (scalarImage k xs)) (cap : i+scalarBits n k ≤ a) (hj : j ≤ Machine.field n) :
    Gives m a (scalarQuery n i k j) (locate natural xs j).out (queryFee n (Machine.field n) k) := by
  refine query_ok _ (Holds.tape h valid.1) (field_size hj) ?_ valid.1 ?_
  · intro z hz
    exact ⟨field_size ((valid.2 z hz).le.trans s),fields_inj ..⟩
  · unfold scalarBits at cap
    rw [Nat.succ_mul k] at cap
    have : 0 < stride n (Machine.field n) := by unfold stride; omega
    omega

def vectorWords {α : Type} (n : ℕ) (f : α → Segment) : List α → Segment
  | [] => writeBits []
  | x::ys => cat (digits n) (f x) (vectorWords n f ys)

theorem vector_words {α : Type} (xs : List α) {f : α → Segment} {g : α → Word n}
    (h : ∀ i ∈ xs, Gives m a (f i) (g i) t) :
    Builds m a (vectorWords n f xs) (xs.flatMap (fun j => bits (g j))) (1+xs.length*t) := by
  induction xs with
  | nil => exact (written []).more (by simp)
  | cons x xs ih =>
    have p := Builds.cat (h x List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))
      (bits_length _)
    exact p.more (by rw [List.length_cons,Nat.succ_mul xs.length]; omega)

theorem vector_slot {α : Type} (ys : List α) (g : α → Word n)
    (h : Holds m i (ys.flatMap (fun j => bits (g j)))) (hj : j < ys.length) :
    Holds m (slot n i j) (bits (g ys[j])) := by
  induction ys generalizing i j with
  | nil => simp at hj
  | cons x ys ih =>
    rw [List.flatMap_cons] at h
    obtain ⟨p,q⟩ := split_holds h
    rw [bits_length] at q
    cases j with
    | zero => simpa [slot] using p
    | succ j =>
      have r := ih q (Nat.lt_of_succ_lt_succ hj)
      rw [slot,Nat.succ_mul j,show i + (j*digits n + digits n) =
        i+digits n+j*digits n by omega]
      exact r

end PolyspacePoset.Store
