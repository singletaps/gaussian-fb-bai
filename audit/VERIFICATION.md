# Local verification record

The runs below were made on 2026-12-16. The [formalization map](../FORMALIZATION.md)
describes exactly which claims they address. All paths in the commands are
relative to the repository root.

## Environment and results

| Check | Local result |
|---|---|
| `bash lean/verify_lean.sh` | Exit 0 in WSL2, with an existing Lake build cache. No warnings reported in the final build. [Log](lean-run.txt) |
| `python verification/verify_python.py` | Exit 0 on Windows with CPython 3.10.11 and the [pinned dependencies](../requirements.txt). [Log](python-run.txt) |
| `python verification/verify_python.py --fast --stress` | Exit 0. The additional 2,000 random trials use floats and carry no proof weight. [Log](python-stress.txt) |
| Negative tests | The audit rejects missing, repeated or renamed targets, unapproved axiom dependencies, unexpected output and incomplete module coverage. The native tests include duplicate slice and block indices, missing parameters and trailing data. [Test cases](../verification/test_checks.py) |

Lean 4.36.0 was used with the Mathlib v4.36.0 revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in
[lake-manifest.json](../lean/lake-manifest.json). The combined run used existing project and Mathlib caches.
The additional checker was compiled locally. A separate kernel replay checked
[five selected modules](individual-replay.txt) against their imports.
An initial multi-module invocation of leanchecker terminated with signal 11.
The same modules each passed in a separate process with one worker thread.
The [additional spec and assembly proof](assembly-replay.txt) also passed individual replay. No claim is made about a clean build time or a hosted CI run.

## What the axiom audit checks

- [Audit.lean](../lean/Audit.lean) prints the transitive axiom dependencies
  of 70 distinct named declarations. [The recorded output](AXIOMS.txt)
  contains one axiom-free statement, `Theorem7.shift_menu_size`, and 69
  statements using `propext`, `Classical.choice` and `Quot.sound`.
- [LibraryAudit.lean](../lean/LibraryAudit.lean) enumerates project declarations
  in the imported environment, rejects local axioms and checks Lean's axiom
  reports against the same allowlist. [The module list](MODULES.txt) is checked
  against the sources under `lean/GaussianBAI/` plus the library root, excluding
  the standalone streaming executable. The audit reports 61 modules, 4,920
  declaration entries and 2,605 theorem entries, including generated entries.
  The three additional files with names starting in `Review` are outside that
  import tree. The script also prints the axiom sets of the three assembly
  theorems, separately from the 70 named library declarations.
- These checks use Lean's import machinery and axiom summaries. They do not
  constitute a fresh kernel replay of every compiled dependency. A well-typed
  theorem can still express a weaker claim than its intended source.

## Certificate inventory

[SHA256SUMS](../verification/SHA256SUMS) fixes the bytes of the three bundled
inputs. Hashes detect input changes. The mathematical checks run separately.

| Case | Lean evidence | Python evidence |
|---|---|---|
| Three arms, Theorem 7 | Kernel reduction over 164 triangle leaves, plus the shift-code membership tests | 164 leaves and 185 distinct instances including reflections |
| Three arms, Theorem 9 | Kernel reduction of the sharded trees | 968 leaves in case B1 and 6,440 in case A |
| Four arms, Part 3 | Embedded perspective certificate | 300 dual leaves |
| Four arms, Part 4 | 22 embedded trees with 236 leaves | The checker subdivides the 22 pieces afresh and reaches 396 leaves |
| Four arms, Part 5 | Bound for each ordered pair of distinct indices | 12 corner cases |
| Four arms, Parts 6–7 | Streaming and typed native replay | Separate implementation using the same archive |

The two Part 4 counts refer to **different subdivision trees**. In particular
the S3 and S4 boundary cases require attention when $s\ge a_q$. On a slice with
one of $q_3,q_4$ fixed to $a_q$, the other coordinate can exceed $a_q$. In this
range $|q_3-q_4|\le\min(s,2\rho-s)$. The pieces `A1a-S34-1` and `A1a-S34-2`
split at $s=\rho=9/100$. See [the embedded data](../lean/GaussianBAI/Certs/K4CenterBallA.lean)
and [the second calculation](../verification/small_k/verify_k4_exact_proof.py).

### Native replay breakdown

| Domain | Dual | Center | Corner | Empty | Total |
|---|---:|---:|---:|---:|---:|
| Slice 0 | 7,369 | 316 | 6 | 0 | 7,691 |
| Slice 1 | 10,576 | 358 | 5 | 0 | 10,939 |
| Slice 2 | 2,685 | 120 | 4 | 0 | 2,809 |
| Slice 3 | 1,886 | 75 | 4 | 0 | 1,965 |
| Interior | 322,846 | 6,973 | 0 | 9,164 | 338,983 |
| **Total** | **345,362** | **7,842** | **19** | **9,164** | **362,387** |

The 23,404 slice leaves and 338,983 interior leaves exclude Parts 1–5.
The streaming replayer reports the counts. The Python suite checks the
profile, and the checksums pin the exact files. The [second reader](../lean/ReviewNative.lean)
constructs 400 slice blocks and 175 interior blocks. It evaluates the
[Boolean condition](../lean/ReviewSpec.lean#L46) of the global theorem.
In a [separate negative test](rejection.txt), both readers rejected an input
with the first dual weight changed from 5000 to 5001.
Python prints decimal approximations and elapsed times. Its optional NumPy
diagnostics and the certificate search programs are separate from the exact
inequality checks.

## Workflow

The [proposed workflow](../.github/workflows/verify.yml) runs the quick Python
checks on pushes to the main branch and on pull requests. A manual run adds
the full Python suite and the Lean job. The hosted workflow was not executed.
