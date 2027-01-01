import URMPostorderGraphSignedPacket

/-!
Use all available payload positions, so the sign is always last.
A virtual upper bound on the record count changes only the width
proof. The evaluator need not construct that number or extra records.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Bitmap
open Trial Profiles
variable {p w R j h : Nat} {es : List (Row p w)}

theorem extendWidth {m : Nat} (le : width m w ≤ R) :
    ∃ n, m ≤ n ∧ width n w = R := by
  let k := R-w-2
  have exp : m.log2 ≤ k := by unfold k; unfold width at le; omega
  have lt : m < 2^(k+1) := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ exp))
  have pos : 0 < 2^k := Nat.pow_pos (by decide)
  rw [Nat.pow_succ] at lt
  refine ⟨2^k*2-1,by omega,?_⟩
  have eq : (2^k*2-1).log2 = k := by
    rw [Nat.log2_eq_iff (by omega),Nat.pow_succ]
    omega
  rw [width,eq]
  unfold k
  unfold width at le
  omega

theorem full (ok : Simple.Promise es) (room : Compact.size (Graph.width es) ≤ j)
    (le : width es.length w ≤ R) (pos : 1 ≤ h) :
    Readout.answer (compete R R) (offer room (Nat.le_refl R)) h 0 R (tree es) =
      reply R R (Reference.solve es) ∧
    unpack R (reply R R (Reference.solve es)) = Reference.solve es := by
  obtain ⟨m,bound,rfl⟩ := extendWidth le
  let t := Graph.width es
  let s := width m w
  have count : (Simple.records (tree es)).length ≤ m := by rw [length ok]; exact bound
  have a := tables (tree es) count
  have root : Typed.probe (center t) (Typed.solve (packed t s) (tree es)) =
      (Reference.solve es).map (BitVec.ofInt s) := by
    rw [← equivalent ok]
    unfold s t
    erw [a.2]
    exact lookup _ (Compact.initialValid _) _ _ (fun x hx => (a.1 x hx).1)
  constructor
  · have zero : (codec room s s).key (center t) = 0 := by simp [codec,label,t]
    erw [← zero,Typed.answer (laws room (Nat.le_refl s) pos),root]
    rw [Option.map_map]
    rfl
  · cases eq : Reference.solve es with
    | none => rfl
    | some z =>
      obtain ⟨f,_,hf⟩ := ((Reference.optimum es z).mp eq).1
      have val := score f (tree es)
      rw [Profiles.value,(Degree.root f es).2.1,hf] at val
      change some (trim s (pad s (BitVec.ofInt s z))).toInt = some z
      rw [unpad,signed z (Nat.le_trans val (Nat.mul_le_mul_right _ count))]

end URMBitRun.Graph.Bitmap

#print axioms URMBitRun.Graph.Bitmap.extendWidth
#print axioms URMBitRun.Graph.Bitmap.full
