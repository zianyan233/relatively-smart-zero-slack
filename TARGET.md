# Locked target · Lane 49 · 15 December 2026

Shaddin Dughmi and Alireza F. Pour, [*Relatively Smart: A New Approach for Instance-Optimal Learning*](https://proceedings.mlr.press/v336/dughmi26a.html), in Steve Hanneke and Tor Lattimore (eds.), Proceedings of Thirty Ninth Conference on Learning Theory (COLT 2026), PMLR **336**, 2107–2144, entry `pmlr-v336-dughmi26a`. Section 2, [proceedings PDF p. 6, footnote 4 to the discussion of Definition 2.5](https://raw.githubusercontent.com/mlresearch/v336/main/assets/dughmi26a/dughmi26a.pdf#page=6), volume p. 2112. The question sentence verbatim, with line breaks joined, reads

> It is an interesting and seemingly-challenging question whether fixing η = 0 permits relatively smart learning.

PDF SHA-256 `e5a8a9c91440e9e437d75d1935f16c208402b368ea3e1043a680b325bac500b0`.

## Mathematical target

In the distribution-free realizable binary setting of the main positive result (Theorem 3.2), does every hypothesis class admit a supervised learner, a fixed finite α > 0 and finite sample blowup n(m) with worst-target expected risk at n(m) at most α ε(D,m), for **every** m, marginal D and certifiable rate ε of Definitions 2.1–2.4? The learner has no access to D, ε or a certifier. The allowance η is removed from the inequality and from the choice of sample size. This concerns the endpoint itself, even where ε vanishes.

## Prior-work check

The [arXiv version of the original paper](https://arxiv.org/abs/2603.01346v2) retains this question. The [authors’ sequel](https://arxiv.org/abs/2609.10886v2) resolves Open Question 3.3 about ERM with positive slack and treats semi-supervised learning. Its additive term and sample size depending on η do not give this endpoint. Checked both texts and searched for “relatively smart learning”, Dughmi, Pour, the sequel identifier, “additive error”, “multiplicative”, “without slack” and the zero endpoint. No resolution located on 15 December 2026. This is a literature check, not a guarantee against unindexed or concurrent work.

Checked the 122 entries in `existing_repos.txt`, all 23 explicit exclusions and the visible sibling target files. In particular, the question concerns certifiable instance-dependent rates, distinct from universal ERM learnability, list PAC learning and the distribution shift questions.
