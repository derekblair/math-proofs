import MathProofs.DyadicRank.StoredBodyCount
import MathProofs.DyadicRank.StoredWalkStream
import MathProofs.DyadicRank.StoredLiftBatch

/-! Lower ordinary six-word gates on a variable prefix. All destinations
are independent of the port values. The installer needs no literal slots. -/
noncomputable section
namespace DyadicRank.StoredBody
open StoredBit StoredWalk StoredLift
variable {n r j : ℕ} (q : ℕ)

def lower (t : Code) : Stream.Code (ZMod q) := t.map fun g => .gate (opOf q g)

def program (p : ℕ) (N : Graph n) (a : Fin n) : Plan q :=
  let t := generate p N a
  ⟨n,p,a,lower q t.1,t.2⟩

variable (v : ℕ → ZMod q)

theorem lower_cursor (t : Code) (r : ℕ) :
    Stream.cursor (lower q t ++ ports v r) = cursor (address r) t := by
  induction t with
  | nil => simpa [lower, cursor] using (ports_spec v r).1
  | cons g t ih =>
    change Stream.cursor (.gate (opOf q g) :: (lower q t ++ ports v r)) = _
    rw [Stream.cursor, Stream.dst, ih]
    simp only [opOf, cursor, List.length_cons]
    omega

theorem lower_spaced (t : Code) (r : ℕ) :
    StoredReuse.Machine.spaced (ports v r) (lower q t) := by
  induction t with
  | nil => trivial
  | cons g t ih => exact ⟨ih,le_rfl⟩

theorem input_slot (h : input (address r) j) : ∃ i < r, j = address i := by
  unfold input address at h
  exact ⟨j/2, by omega, by unfold address; omega⟩

theorem lower_live (t : Code) (h : live (address r) t j) :
    j ∈ Stream.live (lower q t ++ ports v r) := by
  induction t with
  | nil =>
    obtain ⟨i,hi,rfl⟩ := input_slot h
    exact (ports_read v hi).1
  | cons g t ih =>
    change j ∈ Stream.live (.gate (opOf q g) :: (lower q t ++ ports v r))
    rw [live] at h
    rw [Stream.live, Finset.mem_insert, Stream.dst, lower_cursor]
    exact h.imp_right ih

theorem lower_legal {t : Code} (h : legal (address r) t) :
    Stream.legal (lower q t ++ ports v r) := by
  induction t with
  | nil => exact (ports_spec v r).2.2.1
  | cons g t ih =>
    exact ⟨ih h.1,lower_live q v t h.2.1,lower_live q v t h.2.2⟩

theorem supplied_program (p : ℕ) (N : Graph n) (a : Fin n) : supplied (program q p N a) := by
  obtain ⟨hl,ho,_⟩ := generate_spec (fun _ x _ => x) (fun _ => 0) p N a
  let v := fun _ : ℕ => (0 : ZMod q)
  let r := width p n
  exact ⟨lower_legal q v (r := r) hl,lower_spaced q v _ r,lower_live q v (r := r) _ ho⟩

theorem program_cursor (p : ℕ) (N : Graph n) (a : Fin n) :
    let c := program q p N a
    Stream.cursor (c.body ++ blank c) = cells p N := by
  change Stream.cursor (lower q (generate p N a).1 ++ ports (fun _ => 0) (width p n)) = _
  rw [lower_cursor, cursor, generate_count]
  rfl

end DyadicRank.StoredBody
