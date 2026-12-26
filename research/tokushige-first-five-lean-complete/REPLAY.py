#!/usr/bin/env python3
"""Verify the final theorem using a serial split build; no prior artifacts required."""
from base64 import b64decode
from pathlib import Path
from subprocess import run
import os, sys

src=Path(sys.argv[1]).resolve()
build=Path(sys.argv[2]).resolve()
build.mkdir(parents=True,exist_ok=True)
lean=os.environ.get("LEAN","lean")
env=dict(os.environ,LEAN_PATH=str(build)+(":"+os.environ["LEAN_PATH"] if os.environ.get("LEAN_PATH") else ""))
def raw(kind):
    return (src/f"TokushigeFive{kind}.lean").read_text(encoding="utf-8")
def layer(kind):
    return raw(kind).removeprefix("import Std\n")
def emit(name, deps, body):
    out=build/f"{name}.lean"
    out.write_text("".join(f"import {dep}\n" for dep in deps)+"\n"+body,encoding="utf-8")
    print(f"Checking {name}",flush=True)
    run([lean,"-j","1","-M","2000","-o",f"{name}.olean",out.name],cwd=build,env=env,check=True)

emit("Core",["Std"],"".join(layer(x) for x in ["SupportPilot","DPLLKernel","DPLLRootGlue","DPLLGeomRoster","DPLLGeometricLift"]))
emit("ResidModel",["Std"],layer("ResidualModel"))
for k in range(6):
    emit(f"Resid{k}",["ResidModel"],"set_option maxRecDepth 20000\n"+layer(f"ResidualK{k}"))
emit("Residual",[f"Resid{k}" for k in range(6)],"set_option maxRecDepth 20000\n"+layer("ResidualGlue"))
emit("Online",["Std"],layer("OnlineLift"))
tape=b64decode("".join((src/f"TokushigeFiveSupportDPLL-{k:02}.b64").read_text().strip() for k in range(5)),validate=True)
shards=[f"Shard{i:02}" for i in range(74)]
for i, name in enumerate(shards):
    cert=run([sys.executable,str(src/"tokushige-five-emit-dpll-lean.py"),"/dev/stdin",
              str(src/"TokushigeFiveSupportDPLL-shards.json"),str(src/"TokushigeFiveDPLLGeomKeys.json"),
              str(i),"--mode","both"],input=tape,capture_output=True,check=True).stdout.decode()
    emit(name,["Core"],cert)
emit("Front",shards,"".join(layer(x) for x in ["DPLLFront-0","DPLLFront-1","DPLLCompose"]))
emit("Final",["Front","Residual","Online"],"set_option maxRecDepth 10000\nset_option maxHeartbeats 0\n"+
     "".join(layer(x) for x in ["DPLLWordLiftForImports","DPLLWordAbsolute","DPLLWordFinal"]))
