# Fixed-budget Gaussian best-arm identification

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25286116.svg)](https://doi.org/10.5281/zenodo.25286116)

**Research draft · Partial Lean 4 formalization · Exact certificate checks**

How much does knowing a reference level help an adaptive sampling rule? The
[manuscripts](docs/高斯最优臂识别.md) give a candidate answer for Gaussian arms
with a known minimum gap. The three-arm case stands out. The analysis gives
a strict loss without the reference, while the four-arm calculation recovers
the reference benchmark.

The [formalization map](FORMALIZATION.md) lists the precise Lean statements.
**No Lean theorem here derives a minimax error exponent from an adaptive
Gaussian experiment.** The probabilistic reductions remain in the manuscripts.
The deterministic three-score recursion now has a [limit theorem](lean/GaussianBAI/Theorem8_K3HjiCeiling.lean#L1741).
For four arms, [the assembly theorem](lean/ReviewAssembly.lean#L167) proves
the global deterministic inequality **if the finite checker accepts**.
The acceptance of this particular archive is evaluated natively.

[中文导读](README.zh-CN.md) · [Verification record](audit/VERIFICATION.md) ·
[Related work](RELATED_WORK.md) · [Formalization metadata](formalization.yaml)

## Question and manuscript results

At each of $n$ rounds a policy selects an arm using past observations and its
own randomness. Arm $i$ yields an independent $N(\mu_i,\sigma^2)$ observation.
The common variance and a lower bound $\Delta>0$ on the gap are known. The
best arm, actual gaps and common location are unknown. The policy recommends
one arm after exactly $n$ samples.

Let $\Theta_\Delta$ be the set of means with a unique best arm $i^*$ such that
$\mu_{i^*}-\mu_j\ge\Delta$ for every $j\ne i^*$. With natural logarithms, the
quantity of interest is

$$
E^*(K)=\lim_{n\to\infty}-\frac{1}{n}\log
\left(\inf_\pi\sup_{\mu\in\Theta_\Delta}
\Pr_\mu^\pi(\widehat i\ne i^*)\right).
$$

In the reference model the policy also knows a number $m$ satisfying
$\bar\mu\le m\le\mu_{i^*}-(K-1)\Delta/K$, where $\bar\mu$ is the average of
the arm means. The table gives **manuscript claims** in units of
$\Delta^2/\sigma^2$.

| Arms | Without a reference | With a reference | Argument |
|---|---:|---:|---|
| $K=2$ | $1/8$ | $1/8$ | [Gaussian comparison](docs/高斯最优臂识别.md) |
| $K=3$ | $125/1152 < E^*(3) \le 543/5000$ at unit scale | $1/9$ | [Two cutoffs and a finite hard set](docs/三四臂无参考值.md), §§4–5 |
| $K=4$ | $3/32$ | $3/32$ | [Adaptive thresholds and certificates](docs/三四臂无参考值.md), §3 |
| $K\ge5$ | $(K-1)/(2K^2)$ | $(K-1)/(2K^2)$ | [Variance lemma](docs/方差引理.md) and [Gaussian reduction](docs/高斯最优臂识别.md) |

The exact three-arm value remains unresolved here. The width of the normalized
interval is $67/720000$. The [reference analysis](docs/小臂数与参考值.md) and
[composite-model recursion](docs/复合模型的指数.md) give the other parts of
the argument. The policies use finite nets and make no efficiency guarantee.

## Reproduce

Run from the repository root in Bash on Linux or WSL. Install
[elan](https://github.com/leanprover/elan), Git, gzip and Python 3.10 first.
The pinned versions are Lean 4.36.0 and Mathlib v4.36.0. The first build can
take substantially longer than a cached run. The large certificate modules
are CPU- and memory-intensive. Set `LEAN_NUM_THREADS=2` if memory is tight.

```bash
(cd lean && lake exe cache get)
bash lean/verify_lean.sh
```

[The script](lean/verify_lean.sh) checks certificate hashes, builds the
library and two native executables, audits axioms and runs rejection tests.
One executable streams 362,387 leaves. The other reads the data into typed
trees and runs the complete Boolean checker used by the proof. To inspect the proofs, start with [the library
entry point](lean/GaussianBAI.lean) or [the 70 named declarations](lean/Audit.lean).

For the separate Python checks, use a virtual environment with the
[pinned packages](requirements.txt). Keep Python assertions enabled.

```bash
python3.10 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
python verification/verify_python.py
```

The faster command `python verification/verify_python.py --fast` omits
Theorem 5. Add `--stress` or `--with-stress-test` for a separate floating-point diagnostic.
The `build_*.py` programs search for certificates and can overwrite inputs.
Reproduction uses the included certificates directly.

## Review and attribution

Gemini assisted with the initial formalization, the concrete Bellman proof
and the soundness of the four-arm tree checkers. Codex assisted with the
causal boundary statement, the global assembly proof, the second reader
and the verification and manuscript revisions. This draft has undergone automated
review. Human review of the definitions, proof correspondence and analytic
steps is still needed. For a discrepancy, please identify the manuscript
section, the Lean declaration and the smallest example that exhibits it.

Citation metadata is provided in [CITATION.cff](CITATION.cff). Released under the [MIT License](LICENSE).
