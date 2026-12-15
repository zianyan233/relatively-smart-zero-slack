# Relatively smart learning without additive error

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Source question](TARGET.md) · [Proof review](REVIEW.md) · [Status](STATUS.md)

**Yes, the additive error can be zero.** In distribution-free realizable binary classification, every proper consistent learner competes with every certifiable rate using a sample size that depends only on the benchmark sample size. This answers [Dughmi and Pour, COLT 2026, §2, footnote 4](https://proceedings.mlr.press/v336/dughmi26a.html).

For a marginal $D$ and $m\ge1$, let $\varepsilon(D,m)$ be any certifiable rate in their Definition 2.4. Then

$$
R_{\mathrm{ERM}}\bigl(D,128m(m+1)^2\bigr)\le 64\,\varepsilon(D,m).
$$

Risk means the worst, over targets in the class, of the expected probability of a mistake on an independent test point. The inequality holds under arbitrary consistent tie-breaking. A zero certificate forces zero expected error. The proof gives a sufficient cubic sample bound and leaves the minimum sample size undetermined.

## Main idea

A certificate can be tailored to $D$ but must bound the associated learner's risk on **every** marginal. Test it on the uniform distribution over the positions in a random pool. Even if a target is chosen after seeing a random training subset, a learner that gets $m$ labels can pick among at most $2^m$ prediction vectors for fixed unlabeled examples and coins.

The hard case is a hypothesis that fits the entire pool yet disagrees with the true target almost everywhere else. If one exists, every training subset admits such a hypothesis. Pick one using only that subset. It predicts the training labels correctly and should miss most of the remaining labels. Its predictions would therefore reveal which points were held out. The proof bounds this information and charges the cost of repeated query indices only when the rare event occurs.

Independent blocks amplify the resulting probability bound. Comparing the two halves of the final sample turns a tail estimate into the stated expectation bound. The learner itself does none of this analysis. It just returns a consistent class member.

## Verification

| Artifact | What it checks |
| --- | --- |
| [Paper](paper/main.pdf) | Complete proof, including the sampling arguments and passage from finite support to general domains |
| [Lean 4](lean/ZeroSlack.lean) · [Build log](lean/build.log) | 21 theorems on coding, averaging, sampling inequalities, the tail bound from an explicit probability profile, and the two-half comparison |
| [Exact replay](verification/verify.py) · [Run log](verify.log) | Integer and rational checks of the coding bound, both sampling experiments and all error-set families on three points containing the empty set |

The Lean theorem `comparison` takes the probabilistic profile as a hypothesis. The paper establishes that profile from the learning definitions. The formalization does not cover the full measure-theoretic statement. See [the review](REVIEW.md) for the correspondence and assumptions.

## Reproduce

Run from the repository root. Python 3.9 or later uses only the standard library. The Lean project pins Lean and Mathlib v4.33.1. The Linux wrapper serializes builds with `flock`. On a new checkout, fetch the Mathlib cache for the imports before compiling.

```sh
python3 verification/verify.py
lean/locked.sh lake exe cache get $(awk '/^import / {print $2}' lean/ZeroSlack.lean)
lean/check.sh
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

The build checks an axiom report for every named theorem. The exact replay uses support-set inversion to evaluate worst consistent risks for all 2,304 observations at $m=2$, including cases with zero certified error.

## Citation

Yuanhongde Wang, *Relatively smart learning without additive error*, independent AI-assisted preprint, December 2026. [Citation metadata](CITATION.cff) · [MIT license](LICENSE).
