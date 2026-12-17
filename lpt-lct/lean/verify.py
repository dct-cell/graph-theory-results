"""Build LPTLCT, check its theorem dependencies and replay them with Lean's kernel."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

BASE = Path(__file__).resolve().parent
ROOTS = [
    "LargeTransversals.lower_bounds",
    "LargeTransversals.logarithmic_lower",
    "LargeTransversals.four_connected",
    "LargeTransversals.Lower.dense_bound",
    "LargeTransversals.Lower.girth_bound",
    "LargeTransversals.Lower.original_threshold_bound",
    "LargeTransversals.Lower.forEveryGirth",
    "LargeTransversals.Lower.logarithmic",
    "LargeTransversals.Lower.growing",
    "LargeTransversals.Lower.abstract_bounds",
    "LargeTransversals.Piece.bounded",
    "LargeTransversals.Piece.bounded_for",
    "LargeTransversals.Aux.exists_good",
    "LargeTransversals.Board.data",
    "LargeTransversals.bounds",
    "LargeTransversals.common_upper",
    "LargeTransversals.fixed_connectivity",
    "LargeTransversals.Lower.fixed_r",
    "LargeTransversals.Lower.simultaneous",
    "LargeTransversals.lower_bounds_full",
    "LargeTransversals.prescribed_lower",
    "LargeTransversals.no_connectivity_threshold",
    "LargeTransversals.Extremal.order_spec",
    "LargeTransversals.Upper.intersecting_upper",
    "LargeTransversals.Upper.elementary_bound",
    "LargeTransversals.Upper.Rail.three",
    "LargeTransversals.Upper.Rail.bcps",
    "LargeTransversals.Upper.Cube.endgame",
    "LargeTransversals.Upper.Rail.three_contacts",
    "LargeTransversals.unbounded",
    "LargeTransversals.no_uniform_bound",
    "LargeTransversals.walk_upper",
    "LargeTransversals.joint_upper_strict",
    "LargeTransversals.Upper.connected_count",
    "LargeTransversals.Upper.clipping_count",
    "LargeTransversals.Upper.Search.Wiring.parity",
    "LargeTransversals.Upper.Search.Wiring.terminals",
    "LargeTransversals.Upper.Search.Wiring.roots",
    "LargeTransversals.Upper.Search.CubeSeparate.separate",
    "LargeTransversals.Upper.Physical.CubeGain.eventually_closing",
    "LargeTransversals.every_pair_and_edge",
    "LargeTransversals.packing_bounds",
    "LargeTransversals.Upper.Packing.transfer",
    "LargeTransversals.Upper.Packing.large_ratio",
    "LargeTransversals.Upper.Packing.prescribed",
    "LargeTransversals.Upper.Packing.logarithmic",
    "LargeTransversals.Upper.Packing.hit_tracks",
    "LargeTransversals.Upper.Packing.shorten_all",
    "LargeTransversals.Upper.Packing.through_edge",
    "LargeTransversals.Upper.Packing.tracks_intersecting",
    "LargeTransversals.Upper.Packing.copies_realize",
    "LargeTransversals.Upper.Packing.split_of_disjoint",
    "LargeTransversals.Upper.Packing.number_le",
    "LargeTransversals.Upper.Packing.attained",
    "LargeTransversals.Upper.Packing.uniform_of_exponent",
    "PolyRail.two_rails",
    "PolyRail.three_contacts",
    "PolyRail.manyPattern",
    "LargeTransversals.Upper.Poly.upper",
    "LargeTransversals.Upper.Poly.integer_bound",
    "LargeTransversals.Upper.Poly.exponent_of_log",
    "LargeTransversals.Upper.Poly.exclusion",
    "LargeTransversals.Upper.Poly.both_bounds",
    "LargeTransversals.Upper.Poly.noArms",
    "LargeTransversals.Upper.Poly.endgame",
    "LargeTransversals.Upper.Poly.Selection.build",
    "LargeTransversals.Upper.Poly.Ready.finish",
    "LargeTransversals.Upper.Poly.BackScale.step",
    "LargeTransversals.Upper.Poly.terminate",
    "LargeTransversals.Upper.Poly.deterministic",
    "LargeTransversals.Upper.Poly.identify",
    "LargeTransversals.Upper.Poly.Bank.bounds",
    "LargeTransversals.Upper.Poly.sparsify",
    "LargeTransversals.polylog_bounds",
    "LargeTransversals.polylog_common",
    "LargeTransversals.polylog_every_pair_and_edge",
    "LargeTransversals.polylog_intersecting",
    "LargeTransversals.polylog_packing",
    "LargeTransversals.Upper.Poly.eventually_regular",
    "LargeTransversals.Upper.Poly.curve_bound",
    "LargeTransversals.OriginalQuestion.answer",
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*args, **kwargs):
    subprocess.run(args, cwd=BASE, check=True, **kwargs)


def in_dependency_order():
    """Order the local modules only. Lake handles the external dependencies."""
    done = set()

    def visit(module):
        if module in done:
            return
        done.add(module)
        source = BASE.joinpath(*module.split(".")).with_suffix(".lean")
        for line in source.read_text(encoding="utf-8").splitlines():
            match = re.match(r"^(?:public )?import (LPTLCT\.[\w.]+)$", line)
            if match:
                yield from visit(match.group(1))
        yield module

    yield from visit("LPTLCT")


def check_export(path):
    names = {0: ""}
    axioms = set()
    found = set()
    # The export uses an indexed table for hierarchical names. Only names
    # and declaration headers are needed here. leanchecker reads every term.
    with path.open("rb") as source:
        for line in source:
            if not re.search(rb'"(?:in|thm|axiom|def|opaque)"\s*:', line):
                continue
            entry = json.loads(line)
            if "in" in entry:
                part = entry.get("str", entry.get("num"))
                suffix = str(part.get("str", part.get("i")))
                prefix = names[part["pre"]]
                names[entry["in"]] = prefix + "." + suffix if prefix else suffix
            for kind in ("thm", "def", "opaque", "axiom"):
                item = entry.get(kind)
                if not isinstance(item, dict) or "name" not in item:
                    continue
                name = names[item["name"]]
                if kind == "axiom":
                    axioms.add(name)
                if kind == "thm" and name in ROOTS:
                    found.add(name)
                if item.get("isUnsafe") or item.get("safety") == "unsafe":
                    raise RuntimeError(f"Unsafe declaration {name}")
                if name.startswith(("sorryAx", "Lean.ofReduce", "Lean.reduceBool", "Lean.reduceNat")):
                    raise RuntimeError(f"Untrusted dependency {name}")
    if found != set(ROOTS):
        raise RuntimeError(f"Missing theorem(s) {sorted(set(ROOTS) - found)}")
    if axioms != ALLOWED:
        raise RuntimeError(f"Unexpected axiom set {sorted(axioms)}")
    print(f"Verified all {len(found)} theorem names in the export.")
    print("Axioms in the proof closure:", ", ".join(sorted(axioms)), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--serial", action="store_true",
                        help="build the project one local module at a time")
    parser.add_argument("--cache", action="store_true",
                        help="fetch the mathlib cache for the imports used here")
    args = parser.parse_args()
    os.environ.pop("LEAN_PATH", None)
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    if args.cache:
        sources = [BASE / "LPTLCT.lean", *(BASE / "LPTLCT").rglob("*.lean")]
        modules = {m for file in sources for m in re.findall(
            r"^public import (Mathlib\.[\w.]+)$", file.read_text(encoding="utf-8"), re.M)}
        run("lake", "exe", "cache", "get", *sorted(modules))
    if args.serial:
        for module in in_dependency_order():
            run("lake", "--wfail", "build", module)
    run("lake", "--wfail", "build")
    with tempfile.TemporaryDirectory(prefix="lptlct-") as tmp:
        target = Path(tmp) / "proofs.ndjson"
        with target.open("wb") as f:
            run("lake", "env", "leanexport", "LPTLCT", "--", *ROOTS, stdout=f)
        check_export(target)
        run("lake", "env", "leanchecker", "--from-export", str(target))


if __name__ == "__main__":
    main()
