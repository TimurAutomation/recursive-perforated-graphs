# Reproducibility

Lean 4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Install the pinned Lean toolchain and obtain the exact dependency lock before running lake build. The default library roots exclude the two intentionally admitted statement oracles using shared definitions; neither challenge module is imported by the solution roots. The corrected source bytes are listed in source-lock.json. The proof library excludes statement and rejection fixtures.

| Result | Solution root | Independent statement | Comparison configuration |
|---|---|---|---|
| Fixed-corner matching and gap | FinalHall.lean | ChallengeHall.lean | proofs/hall/comparator-hall.json |
| All-level Menger domination | SolutionMenger.lean | ChallengeMenger.lean | proofs/menger/comparator-menger.json |

The exact theorem names are in the comparison configurations. The two pairs of exported proofs are included. In an installed compatible Lean Comparator environment (with NanoDa enabled by the configurations), run the comparator from its own Lake project and pass absolute paths to the files below, replacing ROOT with the extracted source package directory. The source package does not claim to implement the comparator executable itself.

    lake comparator --config ROOT/proofs/hall/comparator-hall.json --challenge-from-export ROOT/proofs/hall/challenge.ndjson --solution-from-export ROOT/proofs/hall/solution.ndjson
    lake comparator --config ROOT/proofs/menger/comparator-menger.json --challenge-from-export ROOT/proofs/menger/challenge.ndjson --solution-from-export ROOT/proofs/menger/solution.ndjson

The accepted independent comparisons used the default LeanChecker and NanoDa with standard permitted axioms. The mismatched statement and admitted proof negative controls were rejected. The scientific declarations retain their statements; corrected formal identifiers have been recompiled and exported. The comparison manifest binds the fresh exports and both negative controls. A new consumer build is a separate reproducibility operation.

From scratch copies of certificates/menger/ and certificates/hall/, respectively, run:

    python menger-exact-independent.py menger-exact-all-level.json
    python junction-hall-independent.py junction-hall-defect.json junction-hall-defect.py

The second requires NumPy, NetworkX and SciPy. Both write local result JSON; keep the supplied accepted outputs intact. The finite Hall tests corroborate the universal proof, and the Menger local finite checks are used with the all-level reduction. A finite sample alone does not prove either theorem.

All mathematical proof text and the explicit weight table appear in the full article.

For all delivered controls, run python verify-comparator.py --check-only or python verify-comparator.py --all in a compatible Linux environment. The two statement oracles use shared definitions, not the corresponding solution.
