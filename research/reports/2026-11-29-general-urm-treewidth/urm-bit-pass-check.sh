#!/usr/bin/env bash
# Check just the Init-based additions. Use the installed toolchain of lean/lean-toolchain.
# Arguments are the toolchain directory and a NEW absolute private output directory.
set -euo pipefail
umask 077
src=$(cd "$(dirname "$0")" && pwd)
toolchain=${1:?installed Lean toolchain directory}
out=${2:?new private output directory}
[[ $toolchain = /* && $out = /* && -x $toolchain/bin/lean ]]
mkdir "$out"
export LEAN_PATH="$out" LEAN_SYSROOT="$toolchain"
modules=(
    URMPostorderBitRun URMPostorderPacketHead URMPostorderPacketTime
    URMPostorderTrialClock URMPostorderTrialOrder URMPostorderTrialGrid
    URMPostorderTrialService URMPostorderTrialPass URMPostorderPacketPass
    URMPostorderSeparator
)

check_lean() {
    local log=$1
    shift
    if ! "$toolchain/bin/lean" -M24576 -j1 --trust=0 "$@" > "$log" 2>&1; then
        cat "$log" >&2
        return 1
    fi
    cat "$log"
}

for mod in "${modules[@]}"; do
    file="$src/$mod.lean"
    if grep -Ew 'sorry|sorryAx|admit|native_decide|axiom|unsafe' "$file"; then
        exit 1
    else
        test "$?" = 1
    fi
    sha256sum "$file" >> "$out/sources.sha256"
    check_lean "$out/$mod.log" --root="$src" -o "$out/$mod.olean" "$file"
    test -s "$out/$mod.olean"
    cat "$out/$mod.log" >> "$out/checked.log"
done
sha256sum -c "$out/sources.sha256"
for mod in URMPostorderPacketPass URMPostorderSeparator; do
    python3 -B "$src/urm-repair-log.py" --through "$mod" "$out/checked.log"
done

# Check compiled declarations independently on top of Init. The axiom
# audit below includes generated constants skipped by kernel replay.
cat > "$out/Replay.lean" <<'LEAN'
import Lean.Replay
open Lean

def main (args : List String) : IO Unit := do
  let root::mods := args | throw (IO.userError "expected toolchain path and modules")
  initSearchPath root
  let base ← importModules #[{module := `Init}] {} 0
  let mut all : Std.HashMap Name ConstantInfo := {}
  let mut skip := 0
  for m in mods do
    let parts ← readModuleDataParts #[← findOLean m.toName]
    if h : parts.size = 0 then throw (IO.userError "read failed") else
    let (data,_) := parts[0]
    if data.constants.size == 0 then throw (IO.userError "empty module")
    for ci in data.constants do
      if all.contains ci.name then throw (IO.userError s!"duplicate {ci.name}")
      all := all.insert ci.name ci
      if ci.isUnsafe || ci.isPartial then skip := skip + 1
    IO.println s!"{m} {data.constants.size}"
  discard <| base.toKernelEnv.replay all
  IO.println s!"PASS replay on Init, {mods.length} modules, {all.size} declarations, {skip} unsafe or partial skipped"
LEAN
cat > "$out/Audit.lean" <<'LEAN'
import Lean
import URMPostorderPacketPass
import URMPostorderSeparator
open Lean
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut nmods : Nat := 0
  let mut seen : NameSet := {}
  for mn in env.header.moduleNames, data in env.header.moduleData do
    if mn.toString.startsWith "URMPostorder" then
      for ci in data.constants do
        if (env.find? ci.name).isNone then throwError "missing {ci.name}"
        let axs ← collectAxioms ci.name
        for ax in axs do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "unexpected {ax} in {ci.name}"
          seen := seen.insert ax
        total := total + 1
      nmods := nmods + 1
      logInfo m!"{mn} {data.constants.size}"
  unless nmods == 10 do throwError "unexpected module count"
  logInfo m!"PASS {total} declarations, {nmods} modules, dependencies {seen.toList}"
LEAN
cat > "$out/Test.lean" <<'LEAN'
import URMPostorderPacketPass
import URMPostorderSeparator
open URMBitRun

def expect (ok : Bool) (msg : String) : IO Unit := unless ok do throw (IO.userError msg)

def packetTest (p w m v : Nat) (tail : List Bool) : IO Unit := do
  let l := Packet.stride p w
  let payload := (List.range (l*m)).map (fun i => v.testBit i)
  let bits := Packet.file p w m payload
  let mut s := Packet.start (bits ++ tail)
  for _ in [:Packet.time p w m] do
    expect (Packet.cells s ≤ 5*bits.length+tail.length+7) "space"
    let some t := Packet.step s | throw (IO.userError "early halt")
    s := t
  expect (s == Packet.finish p w m payload tail && (Packet.step s).isNone) "end"
  let mut bad := Packet.start bits.dropLast
  for _ in [:Packet.time p w m] do
    let some t := Packet.step bad | break
    bad := t
  expect (bad.pc != .done && (Packet.step bad).isNone) "short"

open URMBitRun.Trial

def clockTest (d a : Nat) : IO Unit := do
  let mut s := start d a
  let mut count := 0
  for _ in [:d*(5*2^a-2)] do
    expect (cells s ≤ d+a+2) "clock size"
    for w in mark s do
      expect (value w == 2^a-1-count%(2^a) && w.length == a) "wrong trial"
      count := count + 1
    let some t := step s | throw (IO.userError "clock stop")
    s := t
  expect (count == d*2^a && s == start 0 a && (step s).isNone) "clock end"

def callTest (d a : Nat) : IO Unit := do
  let f : Handler (List Bool × List Nat) := fun (w,saved,xs) =>
    match saved with
    | [] => (false,[],w,xs)
    | bits => (true,bits,[],value bits :: xs)
  let mut s := (start d a,([] : Word),([] : List Nat))
  for _ in [:d*(6*2^a-2)] do
    let some t := drive f s | throw (IO.userError "client stop")
    s := t
  expect ((drive f s).isNone && s.1 == start 0 a && s.2.1 == [] &&
    s.2.2 == (List.replicate d (List.range (2^a))).flatten) "restoration"

def gridTest (j h l r : Nat) : IO Unit := do
  let xs := List.range l
  let ys := List.range r
  let one := fun (x y k : Nat) =>
    if (x+y+k)%3 == 0 then none else some ((x*101+y*11+k)%13)
  let a := j+(j+h)
  let mut s := start 1 a
  let mut res : List Nat := []
  for _ in [:cycle a] do
    for w in mark s do
      res := update (grid j h xs ys one) List.cons w res
    let some t := step s | throw (IO.userError "grid stop")
    s := t
  expect (res == raw h xs ys one) "row order"

-- A synthetic client tests switching and ordered node closes.
-- Its high-level callbacks have no claim to be single bit steps.
def processTest (d j h : Nat) : IO Unit := do
  let a := j+(j+h)
  let jobs : Jobs (List (List Nat)) Nat Nat Nat (List Nat) := {
    left := fun prev => List.range (prev.length % (2^j+1))
    right := fun _ => List.range (2^j)
    branch := fun prev i k t =>
      if (i+k+t+prev.length)%4 == 0 then none else some (i*100+k*10+t)
    put := List.cons
    empty := []
    save := fun prev rows => rows::prev }
  let x := (([] : List (List Nat)),([] : List Nat))
  let bits := Packet.file 2 1 1 (List.replicate 8 false)
  let prep : Process.Setup (List (List Nat) × List Nat) → Option _ :=
    fun (p,_,_) => if p.pc == .done then some (Packet.start [],start d a,x) else none
  let run := Process.step x prep (fun (w,y) => (true,w,jobs.event j h (value w) y))
  let mut u := Process.Phase.input (bits |> Packet.start)
  for _ in [:Packet.time 2 1 1+3+d*cycle a] do
    let some next := run u | throw (IO.userError "early phase halt")
    u := next
  let .solve (clock,y) := u | throw (IO.userError "wrong phase")
  expect (clock == start 0 a && (run u).isNone && y == (jobs.eval h d [], [])) "node closes"

def main : IO Unit := do
  let mut tests := 0
  for p in [:4] do
    for w in [:4] do
      for m in [:4] do
        for v in [:2^(min 8 (Packet.stride p w * m))] do
          packetTest p w m v [true,false,true]
          tests := tests+1
  IO.println s!"PASS {tests} packet round trips, all prefixes and last-bit truncations"
  for d in [:5] do
    for a in [:11] do
      clockTest d a
      if a > 0 then callTest d a
  IO.println "PASS 55 descending clocks, 50 two-step word restoration clients"
  let mut grids := 0
  for j in [:4] do
    for h in [:4] do
      for l in [:2^j+1] do
        for r in [:2^j+1] do
          gridTest j h l r
          grids := grids+1
  IO.println s!"PASS {grids} padded grids including empty operands, collisions and rejections"
  for d in [:6] do
    for j in [:3] do
      for h in [:3] do
        processTest d j h
  IO.println "PASS 54 packet-to-table synthetic clients, including empty jobs"
LEAN
check_lean "$out/Replay.log" --run "$out/Replay.lean" "$toolchain" "${modules[@]}"
check_lean "$out/Audit.log" "$out/Audit.lean"
check_lean "$out/Test.log" --run "$out/Test.lean"
sha256sum -c "$out/sources.sha256"
