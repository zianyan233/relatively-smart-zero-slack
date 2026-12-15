STATUS: SOLVED

# Relatively smart learning without additive error

**Answer.** Yes, in the distribution-free realizable binary setting of [Dughmi and Pour, COLT 2026, §2, footnote 4](TARGET.md). For every certifiable rate, every marginal and every positive integer m, any proper consistent learner on 128m(m+1)² examples has worst-target expected risk at most 64 times the certified rate at m. This includes a zero benchmark. For m = 0, if allowed, one example suffices.

The [complete proof](paper/main.pdf) uses soundness on empirical marginals, a random training subset, independent blocks and two independent half-samples. It follows the source's measurability assumptions. The sample exponent and constants are upper bounds. Optimality and guarantees for restricted marginal families are outside the conclusion.

## Evidence

- [Adversarial review](REVIEW.md) addresses the target quantifiers, conditioning, collisions, amplification, ties and general domains.
- [Exact verification](verification/verify.py) reproduces [verify.log](verify.log), including all 128 relative error-set families on three points for three laws, exact support distributions at 1,152 and 2,304 draws and a two-point test with arbitrarily small positive benchmark illustrated at q = 2⁻¹⁰⁰.
- [Lean 4.33.1 and Mathlib](lean/ZeroSlack.lean) check 21 theorems with no proof holes or errors. The [axiom reports](lean/build.log) use only propext, Classical.choice and Quot.sound. The formalized comparison assumes an explicit tail profile. The paper constructs it from the statistical experiments and proves the general-domain extension.

Independent AI-assisted preprint, 15 December 2026. No previous resolution was found in the [literature check](TARGET.md). The result has not undergone external peer review.
