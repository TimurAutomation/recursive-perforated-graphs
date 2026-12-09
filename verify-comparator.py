#!/usr/bin/env python3
"""Verify package integrity, or replay the exported proofs with Lake Comparator.

Python 3.11+. Default: input integrity only.
Actual replay requires the pinned Lean toolchain, Lake Comparator, NanoDa,
and bubblewrap in a supported Linux environment.
"""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent

def digest(stream):
    return hashlib.file_digest(stream, "sha256").hexdigest()

def sha(path):
    with path.open("rb") as f:
        return digest(f)

def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)

def member_digest(z, name):
    with z.open(name) as f:
        return digest(f)

def copy_member(z, name, target):
    with z.open(name) as src, target.open("xb") as dst:
        shutil.copyfileobj(src, dst)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check-only", action="store_true")
    mode.add_argument("--packet")
    mode.add_argument("--all", action="store_true")
    args = parser.parse_args()
    inventory = json.loads((ROOT / "SHA256SUMS.json").read_text(encoding="utf-8"))
    from pathlib import PurePosixPath
    require(all(not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts and "\\" not in n for n in inventory), "unsafe manifest paths")
    actual = {f.relative_to(ROOT).as_posix() for f in ROOT.rglob("*") if f.is_file() and f != ROOT / "SHA256SUMS.json"}
    require(actual == set(inventory), "package member set mismatch; use a fresh extraction")
    require(all(not (ROOT / n).is_symlink() and (ROOT / n).is_file() and sha(ROOT / n) == h for n,h in inventory.items()), "package inventory mismatch")
    meta = json.loads((ROOT / "verification-replay.json").read_text(encoding="utf-8"))
    packets = meta["packets"]
    require(args.packet is None or args.packet in packets, "unknown packet")
    require(sha(ROOT / "Proof-Exports.zip") == meta["export_archive_sha256"], "proof export archive mismatch")
    require(sha(ROOT / "Verification-Replay.zip") == meta["replay_archive_sha256"], "replay archive mismatch")
    with zipfile.ZipFile(ROOT / "Proof-Exports.zip") as positive, zipfile.ZipFile(ROOT / "Verification-Replay.zip") as negative:
        require(json.loads(negative.read("replay-lock.json")) == packets, "replay lock mismatch")
        index = json.loads((ROOT / "proof-index.json").read_text(encoding="utf-8"))
        require(len(index) == sum(len(r["theorems"]) for r in packets.values()), "theorem index length")
        require(len({x["theorem"] for x in index}) == len(index), "duplicate theorem index")
        for name,row in packets.items():
            require(set(row["theorems"]) == {x["theorem"] for x in index if x["packet"] == name}, name + " theorem coverage")
            cfg = json.loads(negative.read(name + "/positive.json"))
            require(cfg["theorem_names"] == row["theorems"] and cfg["solution_module"] == row["solution_module"] and cfg["challenge_module"] == row["challenge_module"], name + " config identity")
            require(cfg["permitted_axioms"] == row["allowed_axioms"] and cfg.get("enable_nanoda") is True, name + " kernel configuration")
            for role,ref in row["positive_exports"].items():
                require(member_digest(positive, ref["member"]) == ref["sha256"], name + " export identity")
            for member,h in row["members"].items():
                require(member_digest(negative, name + "/" + member) == h, name + " replay member identity")
            print("INPUTS_OK", name, len(row["theorems"]), flush=True)
        print("Verified package inputs:", len(packets), "packets,", len(index), "theorems; no new kernel verdict.", flush=True)
        if not (args.all or args.packet):
            return
        version = subprocess.check_output(["lean", "--version"], text=True, cwd=ROOT)
        require(meta["lean_version"] in version and meta["lean_commit"] in version, "wrong Lean toolchain")
        for name in packets if args.all else [args.packet]:
            row = packets[name]
            with tempfile.TemporaryDirectory(prefix="grid-proof-replay-") as tmp:
                work = Path(tmp)
                for role,ref in row["positive_exports"].items():
                    copy_member(positive, ref["member"], work / (role + ".ndjson"))
                for member in ("positive.json","wrong.json","admitted.json","wrong.ndjson","admitted.ndjson"):
                    copy_member(negative, name + "/" + member, work / member)
                def compare(config, challenge, solution):
                    cmd = ["lake","comparator","--config",str(work/config),"--challenge-from-export",str(work/challenge),"--solution-from-export",str(work/solution)]
                    r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
                    output = r.stdout + r.stderr
                    print(output, end="", flush=True)
                    return r.returncode,output
                rc,output = compare("positive.json","challenge.ndjson","solution.ndjson")
                require(rc == 0 and "nanoda kernel accepts the solution" in output and "Lean default kernel accepts the solution" in output, name + " positive comparison")
                rc,output = compare("wrong.json","wrong.ndjson","solution.ndjson")
                require(rc == 1 and "Challenge and solution theorem statement do not match" in output, name + " altered statement rejection")
                rc,output = compare("admitted.json","challenge.ndjson","admitted.ndjson")
                require(rc == 1 and "sorryAx" in output and "Illegal axiom detected" in output, name + " admitted solution rejection")
                print("KERNEL_REPLAY_PASS",name, flush=True)

if __name__ == "__main__":
    main()
