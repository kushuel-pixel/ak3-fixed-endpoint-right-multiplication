"""Verify the bundled Lean sources and replay the endpoint theorem and its word-level interpretation."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
TERMINAL = "MoveForcingTerminal"
THEOREM = "AK3.SSeven.Endpoint.SubSynthesis.fixed_endpoint_alternating_or_eight"


def imports(content):
    for line in re.findall(r"^import[ \t]+([^\r\n]+)", content.decode("utf-8-sig"), re.M):
        yield from line.split("--")[0].split()


def replay(ordered, objects, work, jobs):
    lean = os.getenv("LEAN_BIN", "lean")
    version = subprocess.check_output([lean, "--version"], text=True)
    if "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" not in version:
        raise ValueError(f"Expected pinned Lean 4.35.0, found {version}")
    print(version.strip(), flush=True)
    paths = [str(work)]
    if objects:
        paths.append(str(objects.resolve()))
        for name in ("EndpointConclusion", "MoveForcingClose"):
            if not (objects / f"{name}.olean").is_file():
                raise FileNotFoundError(objects / f"{name}.olean")
    if os.getenv("LEAN_PATH"):
        paths.append(os.environ["LEAN_PATH"])
    env = dict(os.environ, LEAN_BIN=lean, LEAN_PATH=os.pathsep.join(paths))
    inputs = dict(ordered) if not objects else {TERMINAL: ordered[TERMINAL]}
    inputs["Review034"] = (HERE / "proof/Review034.lean").read_bytes()
    inputs["Import034"] = f"import Review034\n#print axioms {THEOREM}\n".encode()
    rules = [".DELETE_ON_ERROR:"]
    if objects:
        rules.append(".PHONY: " + TERMINAL + ".olean Review034.olean Import034.olean")
    for name, content in inputs.items():
        stem = name.replace(".", "/")
        source = work / (stem + ".lean")
        source.parent.mkdir(parents=True, exist_ok=True)
        if not source.exists() or source.read_bytes() != content:
            source.write_bytes(content)
        dependencies = [n.replace(".", "/") + ".olean" for n in imports(content) if n in inputs]
        rules.append(f"{stem}.olean: {stem}.lean " + " ".join(dependencies))
        rules.append('\t"$$LEAN_BIN" -j1 -s 32768 -T 1000000 -o "$@" "$<"')
    subprocess.run(["make", "-f", "-", "-j", str(jobs), "Import034.olean"],
                   input="\n".join(rules) + "\n", text=True, cwd=work, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--sources-only", action="store_true")
    mode.add_argument("--objects", type=Path, help="reuse a complete compatible endpoint object directory")
    parser.add_argument("--build-dir", type=Path, help="keep intermediate files in a dedicated directory")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    proof = HERE / "proof"
    ordered = {
        ".".join(p.relative_to(proof).with_suffix("").parts): p.read_bytes()
        for p in sorted(proof.rglob("*.lean")) if p != proof / "Review034.lean"
    }
    digest = sha256()
    for name, content in sorted(ordered.items()):
        digest.update(f"{name} {sha256(content).hexdigest()}\n".encode())
    print(f"source modules={len(ordered)} sha256={digest.hexdigest()}", flush=True)
    if digest.hexdigest() != "f249a29e7bdf91d59e2fc59a4588ef7a2f7a720646539c2ba10bef2edd1b5103":
        raise ValueError("Source closure differs from the reviewed version")
    if args.sources_only:
        return
    if args.build_dir:
        work = args.build_dir.resolve()
        work.mkdir(exist_ok=True, parents=True)
        # Never mix an object-assisted run with a source rebuild.
        marker = work / ".terminal-replay"
        signature = "\n".join([digest.hexdigest(), str(args.objects.resolve() if args.objects else ""),
                               os.getenv("LEAN_PATH", ""), os.getenv("LEAN_BIN", "lean")])
        if any(work.iterdir()) and (not marker.exists() or marker.read_text() != signature):
            raise ValueError("Use a separate empty directory for this build configuration")
        marker.write_text(signature)
        replay(ordered, args.objects, work, args.jobs)
    else:
        with TemporaryDirectory(prefix="ak3-terminal-") as directory:
            replay(ordered, args.objects, Path(directory), args.jobs)


if __name__ == "__main__":
    main()
