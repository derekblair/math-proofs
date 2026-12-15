import MathProofs.PolyspacePoset.BitRecords

/-! Bounds for actual return files at arbitrary recursion fuel.
Keep the incoming and outgoing accumulators, both returned children
and two insertion layers during an update. -/
namespace PolyspacePoset.Serial
open Machine Finset
variable {n : ℕ} {p : Machine.Matrix n}

def Fits (t : MatrixFile n (Point p)) :=
  t.length ≤ width n ∧ ∀ a ∈ t, Short a.1

theorem Fits.bits {t : MatrixFile n (Point p)} (h : Fits t) : fileBits t ≤ boardBits n := by
  rw [storage _ h.2]
  exact Nat.mul_le_mul_right _ (h.1.trans (Nat.le_succ _))

theorem returned [PartialOrder (Point p)] [DecidableLT (Point p)] {xs q a : List (Point p)} {Q A : Finset (Point p)}
    (hn : xs.Nodup) (k : ℕ) (hq : Enumerates q Q) (ha : Enumerates a A)
    (size : Q.card + A.card ≤ n) :
    Fits (descend n (labels p) xs k q a).out := by
  have sim := (descend_sim (labels p) hn k hq ha size).1
  let t := (descend n (labels p) xs k q a).out
  change (t : Multiset _) = (walk (machine n) xs k Q A).out at sim
  obtain ⟨e,w,_⟩ := tracks_walk xs k size
  rw [← sim,Multiset.coe_card] at w
  refine ⟨w,?_⟩
  intro r hr
  have h : r ∈ (t : Multiset _) := hr
  have spec := measured_spec binRules 0 xs k Q A
  rw [spec.1] at e
  obtain ⟨g,hg⟩ := walk_shape xs k Q A
  rw [sim,e,hg] at h
  simp only [encode,cache,Multiset.map_map] at h
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp h
  exact domain_short size hx

theorem simultaneous {a b c d : MatrixFile n (Point p)}
    (ha : Fits a) (hb : Fits b) (hc : Fits c) (hd : Fits d) :
    fileBits a + fileBits b + fileBits c + fileBits d + 2*boardBits n +
      32*recordBits n + testCost n ≤ control n := by
  have := ha.bits
  have := hb.bits
  have := hc.bits
  have := hd.bits
  have := test_fits n
  omega

def eqBits : List Bool → List Bool → Job Bool
  | [],[] => ⟨true,unit⟩
  | a::as',b::bs =>
    let r := eqBits as' bs
    ⟨(a == b) && r.out,together (fixed 5) r.cost⟩
  | _,_ => ⟨false,unit⟩

theorem eqBits_spec (a b : List Bool) :
    ((eqBits a b).out = true ↔ a = b) ∧ (eqBits a b).cost.time ≤ 5*a.length+1 := by
  induction a generalizing b with
  | nil => cases b <;> simp [eqBits,unit]
  | cons x a ih =>
    cases b with
    | nil => simp [eqBits,unit]
    | cons y b =>
      obtain ⟨h,k⟩ := ih b
      simp [eqBits,fixed,together,h]
      omega

def fields (c : Cell) := [c.row,c.left,c.right,c.score]

def compareCell (c d : Cell) : Job Bool :=
  let f := fun b : List Bool × List Bool => eqBits b.1 b.2
  scanAll f and true ((fields c).zip (fields d))

theorem cell_match (a : Index p × Word n) (k : Index p) :
    (compareCell (writeCell a) (writeCell (k,(0 : Word n)))).out = true ↔ a.1 = k := by
  have h (i j : ℕ) : fieldBits n i = fieldBits n j ↔ i = j :=
    ⟨fun e => by simpa only [field_read] using congrArg (fun z => List.count true z) e,
      fun e => by rw [e]⟩
  have g (x y : Option (Point p)) : tagCode x = tagCode y ↔ x = y :=
    ⟨fun e => by simpa only [tag_read] using congrArg (tagRead p) e,fun e => by rw [e]⟩
  simp [compareCell,every,fields,writeCell,(eqBits_spec ..).1,h,g,Prod.ext_iff]

theorem cell_time {a : Index p × Word n} (ha : Short a.1) (c : Cell) :
    (compareCell (writeCell a) c).cost.time + 4*digits n + 1 ≤ control n := by
  have sz := cell_size a ha
  have k (b) (hb : b ∈ (fields (writeCell a)).zip (fields c)) :
      (eqBits b.1 b.2).cost.time ≤ 5*recordBits n+1 := by
    have m := List.of_mem_zip hb
    have l : b.1.length ≤ recordBits n := by
      rw [← sz]
      unfold Cell.bits
      have w := m.1
      simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at w
      rcases w with h|h|h|h <;> rw [h] <;> omega
    exact (eqBits_spec ..).2.trans (by omega)
  have z := scanAll_time (fun b : List Bool × List Bool => eqBits b.1 b.2) and true _ k
  change (compareCell (writeCell a) c).cost.time ≤ 4*(5*recordBits n+1+1)+1 at z
  have t := test_fits n
  unfold recordBits at *
  omega

end PolyspacePoset.Serial
