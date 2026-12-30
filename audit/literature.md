# Evidence and boundaries of the contribution

30 December 2026. Comparison of the preprint with identified prior work. No exhaustive priority or patent search is implied.

## Problem matching

[Baldi and Kočvara, arXiv:2612.07255v1](https://arxiv.org/pdf/2612.07255v1) use the total degree of each complete weighted sum of squares on p. 4. The prediction following Conjecture 3 on p. 8 concerns an exponent. Their Problem 13 on pp. 22–23 has generators x, y and 1−x²−y² and the polynomial xy+x³+y³+ε(x+y) for 0<ε≤1. They calculate κ=(3+2ε)/ε. The fitted relaxation order in Table 13 on p. 19 is more specific. We do not establish that leading constant.

[Grouped.lean](../lean/Grouped.lean) and [HDGrouped.lean](../lean/HDGrouped.lean) use the total degree of each entire weighted sum of squares. They establish the bridge to the termwise rules. [P13.problem13](../lean/Main.lean) states that a certificate at any degree n exists if and only if d≤n for the same d that satisfies the explicit bounds. It uses the source's explicit formula for the condition number.

## What was already known

| Reference | Scope relevant to this paper |
|---|---|
| [Lee, theorem 3B and open bounds](https://github.com/kpcpark/putinar-degree-bounds), [theorem list](https://github.com/kpcpark/putinar-degree-bounds/blob/main/PutinarDegree/Statement.lean#L76-L83) | Gives the correct upper exponent for Problem 13. The list records the matching lower bound among the remaining questions. The dyadic proof in this project gives a separate construction. |
| [Goel, Hexagon 2612.00320v2](https://hexagonmath.org/pdf/2612.00320v2) | Uses polynomial difference quotients and extrapolation for constant perturbations on the simplex and on lenses. |
| [Ganz, Hexagon 2612.06950v1, Sections 8 and 12–14](https://hexagonmath.org/pdf/2612.06950v1#page=36) | Proposition 12.2 gives a fixed-representation criterion, a constant-margin lower bound, and sharpness under an additional complete-pair decomposition. Propositions 12.4–12.5 and (12.3) establish a two-parameter law for the product of two constraints. Theorem 12.1 treats a constant perturbation with fixed higher-order terms. Theorem 13.1 treats perturbations of power products. Section 14 uses a polynomial cutoff. |
| [He, Sharp Putinar degree at transverse polynomial corners](https://api.datacite.org/dois/10.5281/zenodo.24909439) | The abstract of version 1.1 describes a cube pullback for two constraints. We credit that precedent for the substitution step. We relied on the DataCite abstract. |
| [Blomenhofer et al., Theorem 2.10](https://arxiv.org/pdf/2610.24638#page=7) | The general upper bound uses the fourth-root cube estimate. See the [port provenance](../lean/vendor/NOTICE) and the direct application in [CubeSource.lean](../lean/CubeSource.lean). The initial proof used the simplex estimate of Theorem 2.19. The released proof uses Theorem 2.10 throughout. |
| [Vargas and Laurent, Theorems 9–10](https://arxiv.org/pdf/2302.04690#page=17) | The low-dimensional decomposition and the Horn example are classical. The application here concerns the degree law, including all square-free simplex products. |
| [TrureTuring on the general conjecture](https://www.trureturing.org/research/baldi-kocvara-2026-conjecture-3/) | The unrestricted conditioning statement is distinct from the numerical exponent questions. |

## What should be assessed independently

1. The local obstruction in Section 3 uses an open set of short feasible rays. Its quantitative control of the quadratic jet is uniform over the number of squares. A nonzero differential at an active generator must be positive along each chosen direction.
2. Theorem 3 converts a constant-margin certificate to a lift that vanishes at the corner for polynomials in the square of an ideal. Equations (10)–(11) avoid any closure assumption under products of arbitrary module elements.
3. Theorem 1 obtains the two-parameter law for arbitrary copositive matrices outside the permitted cone. The extra decomposition required for the upper bound in Ganz Proposition 12.2 is dispensed with here. Even if the constant-margin upper bound is viewed as a direct cube substitution, the vanishing-margin transfer and the combined lower bound should be compared separately.
4. Problem 13 is close to the existing two-constraint literature. The general classification is the principal contribution proposed for review. Independent proof verification and precedence are different questions.

## Search limits

Searches included arXiv, indexed Hexagon and Zenodo records, DataCite, NextRxiv, public GitHub material and TrureTuring. Search terms included both preprint IDs, exact titles, the names of the authors, Problem 13, P13, quarter disk, strict complementarity, Putinar degree, transverse corners, the first missing face, copositive, Horn, constraint products and vanishing perturbations. No retrieved source stated the same complete classification under these hypotheses. Some metadata queries timed out or returned no indexed records. Unindexed work, new versions, and equivalent statements in different notation remain possible.

