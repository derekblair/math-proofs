import Lean.Elab.Term

/-! The elaborator reads a hexadecimal string in balanced chunks to avoid
quadratic work on very long literals. It emits only a Nat literal. No part
of the proof depends on faithful decoding. -/

namespace Kirkman27

private def hexPart (s : ByteArray) (pos : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, len =>
    if len ≤ 64 then
      Id.run do
        let mut z := 0
        for i in [pos:pos+len] do
          let c := s[i]!.toNat
          z := z*16 + if c < 97 then c-48 else c-87
        return z
    else
      let k := len / 2
      (hexPart s pos n (len-k) <<< (4*k)) + hexPart s (pos+len-k) n k

open Lean in
elab "traceNat " s:str : term => do
  let bytes := s.getString.toUTF8
  return mkRawNatLit (hexPart bytes 0 40 bytes.size)

end Kirkman27
