# Adversarial review

This is an internal proof audit. It records possible failures of the argument in [the paper](paper/main.pdf), including the hypotheses that prevent them.

## Is this already a consequence of the sequel?

Taking a positive allowance to zero in [Dughmi and Pour II, Theorem 3.1](https://arxiv.org/abs/2609.10886v2) sends its stated sample size to infinity. Even an additive error exponentially small in $m$ leaves an uncontrolled range of benchmarks. The new argument fixes one sample size for each $m$ and gives a comparison without an additive term. The target is [footnote 4](TARGET.md), separate from Open Question 3.3. Both the proceedings version and the original authors' arXiv v2 were checked. Searches can miss concurrent work.

## Can the learner exploit knowledge of the marginal or of the target?

No step of the algorithm receives those inputs. It returns an arbitrary consistent member of the given class. Fixing $D,h$ in the analysis permits worst-case choices on finite supports. In the proof, the selectors that maximize distance, the threshold $d$, the block sizes and the certificate are all analytical devices. They may differ for different $D,h$. Every actual proper consistent output satisfies the resulting bound. This also covers randomized tie-breaking.

## Could an inconsistent or improper learner evade the counting bound?

The competing learner $A$ can be improper. Conditional on the unlabeled query indices, pool and a random tape independent of the switches, varying the $m$ labels gives at most $2^m$ vectors of predictions. The distribution-specific information in $A$ was fixed with the marginal. It cannot include the fresh switch vector. If randomization is specified separately for each input, couple the finitely many possible inputs on a common random tape, preserving each law. The final learner $B$ must be proper and consistent for the worst consistent error comparison.

## Is the penalty for training mistakes too large?

On the training set $g_s=h$. If the prediction makes $U$ training mistakes and disagrees with $g_s$ at $W$ real positions overall, at most $W-U$ discrepancies remain on the test set. Hence $V_s\le T+W-U\le T-2U+2W$. Dummy positions contribute zero to all three counts. For a fixed vector the three expected switch factors are $1,35/36,2/3$. The potential of the most favorable adaptive choice is bounded by the sum of the nonnegative potentials. No independence of the selected message and switches is assumed.

## Does the certificate apply after choosing an empirical target?

For fixed $S,s$, the hypothesis $g_s$ is chosen before the independent index draws. Thus its loss on $Q_S$ is bounded in expectation by the worst-target loss of the same $A$ on that marginal. Soundness holds for this $Q_S$ even when $A$ was tailored to the original $D$. A guarantee sound only on $D$ would be insufficient. A restricted family excluding some empirical marginals would also break this step.

## Does conditioning on the rare event bias the test points?

Yes. A witness on the full sample may exist precisely because the test points are unusual. In the lower bound for (4) replace the full event $F$ by the training-only event $G$ **only for the nonnegative agreement count**. A full witness is feasible on every training subset, so $F\subseteq G$. The maximizer on that subset uses a tie rule fixed independently of the real test points. Given the mask and training values, its expected number of agreements on $G$ is at most $(1-d)|J|$. This argument includes empty training subsets. The count of real test positions has mean $k/2$ independently of $F$, even though their values need not be independent of $F$.

## Can a birthday collision reintroduce an additive error?

An index collision is independent of the pool, including $F$. It costs at most the probability of $F$ times the collision probability. In the distinct-index term, drop the event by nonnegativity, then average the certificate over the original i.i.d. points. For atomic $D$, equality of observed values can occur on distinct indices. The proof counts only index collisions. Dropping $F$ on both terms loses exactly the factor needed to resolve the endpoint.

## Do the tail estimates amplify with changing witnesses?

Existence on the union implies existence on each independent block. The latter events are measurable on finite supports. They can use unrelated witnesses. This gives an upper bound on the union-sample event, with unused sample points discarded. The pair inequality is only invoked at attained distances. No supremum needs to be attained on a general domain.

* If $md\le 1/2$, Bernoulli's inequality forces $d\le4e$.
* In the middle range the ceilings cost at most $5M/d$ and $6md$, where $M=(m+1)^2$. The product is at most $30mM$, within a half-sample. The final comparison $1/(1+2d)\le 1-d$ uses $d\le1/2$.
* At $d\ge1/2$ and $d>32e$, the two bounds give $p\le3/16$ and $(15/32)p\le(5/2)\max(1-d,e)$. Their product yields $p^2\le\max(1-d,e)$ with constant exactly one. A larger constant here could grow exponentially in $m$.
* For $d=1,e=0$ the masked inequality forces $p=0$. For $d=0$ the weak bound holds by multiplication by zero. No step divides by $e$, $p$ or $1-d$.

## Is a weak tail enough for expected risk?

A direct tail integral could lose a logarithm. On the two halves the maxima $X,Y$ are independent with identical laws. Count ties twice to get $\min(X,Y)\le X\mathbf1_{Y\ge X}+Y\mathbf1_{X\ge Y}$. Conditional expectation gives the exact weak-tail quantity at the attained value $X$. A learner on the union is pointwise bounded by the minimum, even if its tie rule uses the complete sample.

## Are there hidden measurability or limit exchanges?

The finite-support bound is for each fixed target and every globally sound learner and certifier pair. To pass to general domains keep all of them fixed. The integrands are the actual bounded losses on $n+1$ points and the certificate on $m$ points. For empirical support size $L$ the total comparison error is at most
$\bigl(\binom{n+1}2+64\binom m2\bigr)/L$.
Only $L$ tends to infinity. Taking the target supremum last avoids measurable selection of infinite-domain maximizers. As in the source, joint measurability of the required sample functions is assumed. The result concerns the information-theoretic model with admissible consistent rules, without computational claims.

## What is machine-checked?

The [Lean source](lean/ZeroSlack.lean) and [build record](lean/build.log) cover the finite coding inequality, averaging, sampling lemmas and the tail-to-expectation argument under their explicit hypotheses. In particular, the profile in Lean includes the two bounds of Proposition 4, block independence in inequality form, and the two-hypothesis inequality. The proof in the paper supplies their statistical interpretation and assembles the sampling experiments. The [exact replay](verify.log) checks finite instances and boundary arithmetic. Neither check certifies priority or replaces the general-domain proof.
