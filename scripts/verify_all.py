#!/usr/bin/env python3
"""Recompute the finite certificates in the paper. Requires Python 3.10 or later."""

import argparse
import json
import os
import random
import sys
import tempfile
from pathlib import Path

import barriers
import census
import cut_certificates
import cyclic
import spectral


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=17, help="seed for the two sampling experiments")
    parser.add_argument("--direct-cuts", action="store_true",
                        help="also iterate over every labelled bipartition at orders 24 and 28")
    args = parser.parse_args()
    if sys.version_info < (3, 10) or not __debug__:
        parser.error("use Python 3.10 or later with assertions enabled")
    certificates = {
        "counterexamples": cut_certificates.verify(),
        "substitution_and_local_moves": barriers.verify(),
        "spectral": spectral.verify(),
        "cyclic_exhaustion": cyclic.exhaustive(),
        "order_six": census.verify(),
    }
    rng = random.Random(args.seed)
    sampled = {"seed": args.seed, "weighted_pivots": barriers.weighted_checks(rng),
               "cyclic_orders": cyclic.sample(rng)}
    if args.direct_cuts:
        cut_certificates.full_vertex_check()
        print("Independently recounted all 142,606,334 unordered proper bipartitions.")
    path = Path(__file__).resolve().parent.parent / "verification_summary.json"
    with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent,
                                     prefix=".verification-", delete=False) as temp:
        try:
            json.dump({"certificates": certificates, "sampling": sampled}, temp,
                      indent=2, sort_keys=True, allow_nan=False)
            temp.write("\n")
            temp.flush()
            os.fsync(temp.fileno())
        except BaseException:
            Path(temp.name).unlink(missing_ok=True)
            raise
    try:
        os.replace(temp.name, path)
    finally:
        Path(temp.name).unlink(missing_ok=True)
    print(f"Verified both counterexamples, 6,583 isomorphism types and 932,570 cyclic step sets "
          f"(sampling seed {args.seed}).")


if __name__ == "__main__":
    main()
