#!/usr/bin/env python3
"""EFL run driver -- this line's own tool.

Why this exists: upstream encodings/efl.py (both v1.0.0 and master) ends
with `b.solveArgs(args)`, but pysms GraphEncodingBuilder.solveArgs
requires a second positional argument `forwarding_args` (sibling scripts
efx.py / kochen_specker.py pass it correctly). Upstream code is NOT
modified (standing rule); this driver replicates efl.py's __main__
exactly -- same parser, same extra arguments, same construction -- and
calls solveArgs(args, []).

Usage (run from the SMS repo root; smsg must be on PATH):
  SMS_SRC=<repo> python3 efl_run.py --n1 13 --n2 55 \
      --selectCriticalSubgraph 14 --args-SMS "--min-chromatic-index-hypergraph 14"
"""
import argparse
import os
import sys


def main():
    src = os.environ.get("SMS_SRC")
    if not src:
        print("SMS_SRC env var must point at the SMS repo root", file=sys.stderr)
        return 2
    sys.path.insert(0, os.path.join(src, "encodings"))

    from pysms.incidince_matrix_builder import getParserIncidence
    # replicate encodings/efl.py __main__ argument set verbatim
    parser = getParserIncidence()
    parser.add_argument("--intersectionMinDegree", type=int)
    parser.add_argument("--intersectionMinDegreeLarge", type=int)
    parser.add_argument("--selectCriticalSubgraph", type=int)
    parser.add_argument("--differentNeighborhood", action="store_true")
    parser.add_argument("--critical", action="store_true")
    parser.add_argument("--hindman", action="store_true")
    parser.add_argument("--maxClosedNeighborhood", type=int)
    parser.add_argument("--neighborhoodMaximal", action="store_true")
    parser.add_argument("--deactivateCovering", action="store_true", default=False)
    parser.add_argument("--vizing", type=int)
    parser.add_argument("--minDegreeAtmost", type=int)
    args = parser.parse_args()

    from efl import EFL
    b = EFL(args.n1, args.n2, staticInitialPartition=args.static_partition)
    b.add_constraints_by_arguments(args)
    b.solveArgs(args, [])  # <-- the one-line difference to upstream efl.py
    return 0


if __name__ == "__main__":
    sys.exit(main())
