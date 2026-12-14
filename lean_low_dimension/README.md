# Five-qubit channel

This directory contains the Lean proofs and numerical verification code for a channel with five input qubits and output dimension 30. The source release includes the programs needed to generate and check a dual SDP witness. The manuscript and precomputed arrays are omitted.

## Lean

Start with [FinalManuscript.lean](lean/FiveQubit/FinalManuscript.lean). The statement `FiveQubit.Manuscript.main` derives the entropy and rate gaps from the explicit bound `FiveQubit.FinalCertificate.SDPBound`. The Lean kernel does not read the witness. The separate integer verifier checks its 625 displacement sectors. The general hierarchy results also state their assumptions on the resolutions of the identity and dual attainment.

With Git and elan installed, run the following commands from this directory. The Lean toolchain and Mathlib revision are pinned.

```sh
cd lean
lake update
lake exe cache get
lake build FiveQubit
lake env lean FiveQubit.lean
lake env lean --run tools/Replay.lean
```

## Python

Use 64-bit Python 3.10 or later on a little-endian machine. The elementary checks require NumPy. The witness search also uses SciPy. The integer verifier builds [fixed.c](verification/fixed.c) using Clang or GCC with signed 128-bit integer support. Leave Python assertions enabled.

From this directory, run the elementary checks without a witness.

```sh
cd verification
python -m pip install -r requirements.txt
python check.py --elementary
```

In the same verification directory, generate a candidate and check all sectors.

```sh
python -m pip install -r search-requirements.txt
python rebuild.py --out proposal.npz
python check.py --factors proposal.npz --csv reproduced.csv
python test.py --factors proposal.npz
```

Only a successful full verification establishes the numerical bound. The floating-point search may produce different candidates across platforms. If needed, repeat the search with more iterations using the `--iterations` option. The target upper bound is 2.269711, giving a mean single-use entropy of at least 0.805289 nats. See [the arithmetic and error estimates](verification/proof.md). The optional `compare.py` checks the original report's SHA-256 digest, so a different feasible witness can pass all sector tests and still yield a different report.

The [independent scripts](independent/) provide additional checks and numerical searches. The estimates from local optimization do not enter the proof. Run `python integrity.py` from this directory to verify the source checksums.
