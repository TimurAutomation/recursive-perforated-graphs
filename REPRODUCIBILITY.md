# Reproducibility

Lean 4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The source-lock.json file binds all 37 Lean modules. The verification directory contains exact Comparator configurations for the standalone Challenge and Solution roots. Statement oracles intentionally contain admitted declarations and are not solutions. The accepted solutions do not import the oracles.

| Scientific section | Verified declaration | Solution | Challenge |
|---|---|---|---|
| hall | RecursivePerforated.FixedCorner.Specification.main | [FinalHall.lean](FinalHall.lean) | [ChallengeHall.lean](ChallengeHall.lean) |
| menger | MengerDomination.Specification.main | [SolutionMenger.lean](SolutionMenger.lean) | [ChallengeMenger.lean](ChallengeMenger.lean) |

The exact accepted proof exports and rejection controls are in Proof-Exports.zip and Verification-Replay.zip, with SHA-256 bindings in verification-replay.json. Both configured kernels accepted all 2 positive comparison groups (2 declarations); all 4 negative controls rejected. No independent human peer review or external registry acceptance is asserted.

From a fresh extraction, run:

    python verify-comparator.py --check-only

This checks the delivered inventory and replay inputs without rerunning the kernels. For proof replay, use a compatible Linux environment with Lean, Lake Comparator, NanoDa and bubblewrap, then run python verify-comparator.py --all or --packet GROUP. The source build using the pinned dependencies is separate. See the article and certificates for the exact mathematical argument and finite checks.

For the finite controls, from scratch copies of certificates/menger/ and certificates/hall/, respectively, run:

    python menger-exact-independent.py menger-exact-all-level.json
    python junction-hall-independent.py junction-hall-defect.json junction-hall-defect.py

The second requires NumPy, NetworkX and SciPy. Finite tests corroborate the universal proofs; they do not replace them.
