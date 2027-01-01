import URMForestMass
import URMForestRoom

/-!
Use the signed field for the objective, followed by a residue modulo
(2^(m+1))^(m+1) for m input edges. Only the table key depends on the
slot count. Use the same residue arithmetic and decoder at every node.
-/
set_option autoImplicit false
namespace URMForestLift.Reduction.Summary.Bits.Program.Residue
open URMBitRun.Graph URMChoice Ordered.Mass
open URMBitRun.Trial (Word)
open ForestFields (Field)
attribute [local instance] ForestTrial.eqKey
variable {t m w R : ℕ}

abbrev Ring (m : ℕ) := ZMod ((2^(m+1))^(m+1))
def seed (m : ℕ) : Ring m := ((2^(m+1) : ℕ) : Ring m)
abbrev Data (m w : ℕ) := Payload (Bitmap.width m w) (Ring m)
def length (m w : ℕ) := Bitmap.width m w + (m+1)*(m+1)

def residue (m : ℕ) : Field (Ring m) ((m+1)*(m+1)) where
  put a := BitVec.ofNat _ a.val
  get x := some (x.toNat : Ring m)
  read a := by
    let : NeZero ((2^(m+1))^(m+1) : ℕ) := ⟨by positivity⟩
    have lt : a.val < 2^((m+1)*(m+1)) := by
      rw [Nat.pow_mul]
      exact ZMod.val_lt a
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt,ZMod.natCast_zmod_val]

def field (m w : ℕ) : Field (Data m w) (length m w) :=
  let s := Bitmap.width m w
  let score : Field (BitVec s) s := ⟨id,some,fun _ => rfl⟩
  score.pair (residue m)

def bits (R : ℕ) (v : Data m w) := Bitmap.pad R ((field m w).put v)

def parse (m w : ℕ) (a : Word) :=
  (field m w).get (Bitmap.trim (length m w) a)

theorem roundtrip (R : ℕ) (v : Data m w) : parse m w (bits R v) = some v := by
  rw [parse,bits,Bitmap.unpad,Field.read]

def codec (t m w R : ℕ) :
    Typed.Codec (ForestKey.Key (t+1)) (Data m w) (Width.key (t+1)) where
  key := ForestKey.put
  bits := bits R
  inj := (ForestKey.codec _ R).inj

def format (t : ℕ) (le : length m w ≤ R) : Ordinal.Format (codec t m w R) R where
  key := ForestKey.get (t+1)
  payload := parse m w
  key_read := ForestKey.read
  payload_read := roundtrip R
  size v := by
    change (bits R v).length = R
    rw [bits,Bitmap.pad,List.length_append,length_word,List.length_replicate]
    omega

def reply (m w R : ℕ) (ans : Option (Value (Ring m))) :=
  Readout.reply R ((ans.map (save (Bitmap.width m w))).map (bits (m := m) (w := w) R))

def decode (m w : ℕ) : Word → Option (Value (Ring m))
  | true :: a => (parse m w a).map Ordered.Mass.read
  | _ => none

theorem exact (R : ℕ) (ans : Option (Value (Ring m)))
    (ok : ∀ x, ans = some x → (BitVec.ofInt (Bitmap.width m w) x.1).toInt = x.1) :
    decode m w (reply m w R ans) = ans := by
  cases ans with
  | none => rfl
  | some x =>
    change (parse m w (bits (m := m) (w := w) R (save _ x))).map Ordered.Mass.read = some x
    rw [roundtrip,Option.map_some]
    exact congrArg some (Prod.ext (ok _ rfl) rfl)

def compete (le : length m w ≤ R) :=
  Ordinal.best (format 0 le) (alg (seed m) (Bitmap.width m w) 0)

def family (le : length m w ≤ R) : Uniform.Family := fun t =>
  Ordinal.branch (format t le) (alg (seed m) (Bitmap.width m w) t)

def step (le : length m w ≤ R) := ZeroProbe.step (Handoff.run Pending.writer
  (Commit.handle (Dispatch.route (Uniform.worker (compete le)
    (Uniform.compile (family le))))))

end URMForestLift.Reduction.Summary.Bits.Program.Residue
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Residue.residue
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Residue.roundtrip
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Residue.format
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Residue.exact
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Residue.step
