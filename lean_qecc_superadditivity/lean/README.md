# Building the Lean proofs

The [paper’s proof guide](../README.md) links the numbered results to their declarations. The build target [QECCVerification.lean](QECCVerification.lean) imports the full proof and checks the transitive axioms of every theorem declared in the 212 project modules.

## Reproduce the check

With [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root. On Windows, you can also download the repository ZIP, extract only `lean_qecc_superadditivity` to a short path, and run the last three commands from its `lean` directory.

```sh
cd lean_qecc_superadditivity/lean
lake exe cache get
lake build
lake env lean QECCVerification.lean
```

The project pins [Lean](lean-toolchain) and [the dependency revisions](lake-manifest.json). The first command inside the project retrieves mathlib's compiled cache. The last command reruns the audit and prints one count per module. Its final line reads

```text
Checked transitive axioms of 1896 theorem declarations in 212 project modules. Only propext, Classical.choice and Quot.sound permitted.
```

The [verification record](verification-log.txt) includes the per-module counts, the principal theorem dependencies, and the modules replayed with Lean’s kernel checker. The audit rejects a project axiom and fails if a theorem depends on `sorryAx` or another axiom outside the three named above.

## Included sources

| Directory | Role and provenance |
| --- | --- |
| [QICLean](QICLean/) | Matrix analysis and entropy lemmas from [QICLean, revision 5074bd3](https://github.com/LionSR/QICLean/tree/5074bd385e4e3f799099010415151cedcce6d3d2). The 17 included modules carry the upstream [Apache 2.0 license](QICLean/LICENSE). |
| [QIT](QIT/) | The direct coding theorem and its dependencies from [QuAIR/Lean-QIT, revision 8a931d4](https://github.com/QuAIR/Lean-QIT/tree/8a931d4bda61ba503cfc0728704cfef5dedf2cff). The 73 modules were checked with this project’s toolchain. See the [provenance record](QIT/UPSTREAM.md) and [Apache 2.0 license](QIT/LICENSE). |
| [OneCoherent](OneCoherent/Concavity.lean) | A supporting finite-ensemble concavity proof from the author’s OneCoherent project. The file derives the entropy inequality from QICLean’s version of Klein’s inequality. |

The public build uses Lean v4.35.0-rc3 and [mathlib revision c55e6e7](https://github.com/leanprover-community/mathlib4/tree/c55e6e786f49471c72fbddbec5415808896aec1e).
