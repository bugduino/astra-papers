"""Rebuild all proof files in import order and audit the resulting environment."""
import concurrent.futures as cf
import os
from pathlib import Path
import re
import subprocess as sp
import sys

root = Path(__file__).resolve().parents[1]
os.chdir(root)
jobs = int(os.environ.get("JOBS", "3"))
if jobs < 1:
    raise SystemExit("Use a positive JOBS value")
modules = {p.stem: p.read_bytes() for p in sorted(Path("src").glob("*.lean"))}
if not modules:
    raise SystemExit("Missing Lean sources")
graph = {}
for name, data in modules.items():
    text = data.decode()
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", text):
        raise SystemExit(f"Review required in {name}")
    deps = set(re.findall(r"^import (\w+)", text, flags=re.M)) - {"Mathlib"}
    if not deps.issubset(modules):
        raise SystemExit(f"Unknown dependency in {name}")
    graph[name] = deps
directory = root / ".build"
directory.mkdir(exist_ok=True)
env = os.environ.copy()
env["LEAN_PATH"] = str(directory) + os.pathsep + env["LEAN_PATH"]
env.setdefault("LEAN_NUM_THREADS", "2")
sp.run(["lean","--version"], check=True)

def compile_module(name):
    with (directory / (name + ".log")).open("wb") as stream:
        result = sp.run(["lean", "-DwarningAsError=true", "-o",
                         f".build/{name}.olean", f"src/{name}.lean"],
                        stdout=stream, stderr=sp.STDOUT, env=env)
    if result.returncode:
        print((directory / (name + ".log")).read_text(), file=sys.stderr)
        result.check_returncode()
    return name

# Schedule long dependency chains first, recompiling every source.
def depth(name):
    if name not in priority:
        priority[name] = 1 + max((depth(m) for m in graph if name in graph[m]), default=0)
    return priority[name]

priority = {}
pending = sorted(modules, key=depth, reverse=True)
done, running = set(), set()
with cf.ThreadPoolExecutor(jobs) as pool:
    while pending or running:
        for name in pending.copy():
            if len(running) >= jobs:
                break
            if graph[name] <= done:
                running.add(pool.submit(compile_module, name))
                pending.remove(name)
        if not running:
            raise SystemExit("Import cycle")
        ready, running = cf.wait(running, return_when=cf.FIRST_COMPLETED)
        for task in ready:
            name = task.result()
            done.add(name)
            print(f"{len(done)}/{len(modules)} {name}", flush=True)

if modules != {p.stem: p.read_bytes() for p in Path("src").glob("*.lean")}:
    raise SystemExit("Sources changed during replay")
sp.run([sys.executable, "check/audit.py"], check=True)
sp.run(["bash", "check/foundations"], env=env, check=True)
