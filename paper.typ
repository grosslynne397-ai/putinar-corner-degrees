#set document(author: "grosslynne397-ai-research", title: "Sharp Putinar degrees for perturbations vanishing at a corner",description: "A two-parameter estimate for copositive forms and a Lean proof for Baldi–Kočvara Problem 13")
#set page(paper:"a4", margin:(left:25mm,right:25mm,top:23mm,bottom:24mm),
 header:context {if counter(page).get().first()>1 {set text(size:8.8pt,fill:rgb("#395469"))
 [SHARP PUTINAR DEGREES AT A CORNER #h(1fr) PREPRINT  /  VERSION 2]
 v(2pt)
 line(length:100%,stroke:0.5pt+rgb("#adc0c7"))}},
 footer:context {set text(size:9pt,fill:rgb("#395469"))
 [30 December 2026  ·  CC BY 4.0  #h(1fr) #counter(page).display()]})
#set text(font:"Libertinus Serif",size:11.8pt,lang:"en",fill:rgb("#151e28"))
#set par(leading:0.74em,spacing:0.84em,justify:true)
#set math.equation(numbering:none)
#show math.equation: set text(font:"New Computer Modern Math")
#show math.equation.where(block:true): set block(above:0.74em,below:0.74em)
#let ink = rgb("#154c60")
#show heading.where(level:1): it => block(above:0.95em,below:0.55em)[#text(size:15.5pt,fill:ink,weight:"bold",it.body)]
#show heading.where(level:2): it => block(above:0.8em,below:0.45em)[#text(size:12pt,weight:"bold",it.body)]
#show link: set text(fill:ink)
#let eq(body, no) = block(width:100%,above:0.68em,below:0.68em)[#grid(columns:(1fr,2.8em),align:(center+horizon,right+horizon),body,text(size:10pt)[(#no)])]
#let thm(name,body) = block(width:100%,above:0.85em,below:0.85em,inset:(left:3.3mm,right:1mm,top:1.1mm,bottom:1.1mm),stroke:(left:0.8pt+ink))[#text(fill:ink,weight:"bold",name) #body]
#show raw: set text(font: ("DejaVu Sans Mono","Consolas","Libertinus Serif"), size: 0.85em)
#let ref(k) = box[\[#k\]]
#let qed = box(width:5.2pt,height:5.2pt,stroke:0.65pt)
#let nn = math.op("cone")
#let sos = math.op("sosdeg")
#let lip = math.op("Lip")
#let pp = math.op("PSD")
#let diag = math.op("diag")
#let dist = math.op("dist")
#align(center)[
  #v(3mm)
  #text(weight:"bold",size:21pt,fill:ink)[Sharp Putinar degrees for perturbations\
  vanishing at a corner]
  #v(2.6mm)
  #text(size:11.7pt)[grosslynne397-ai-research]
  #v(2.1mm)
  #text(size:10.5pt)[#link("https://github.com/grosslynne397-ai")[grosslynne397-ai]  ·  human operator]\
  #text(size:9.2pt,fill:rgb("#425563"))[AI research and formalization by OpenAI Codex  ·  Not peer reviewed]
]
#v(2.5mm)
#block(inset:(left:5mm,right:5mm))[
#set text(size:11pt)
*Abstract.* We study the least degree of weighted sums of squares when an objective is lifted both by a constant and by a function that vanishes on a boundary stratum. For any copositive quadratic form in transverse constraints in a fixed Archimedean quadratic module, with any prescribed family of additional square-free products, we obtain a dichotomy. Either the form has a fixed certificate, or the degree after adding $epsilon$ times the sum of the constraints and a constant $delta$ is of order $min{epsilon^(-1/2),delta^(-1/4)}$. The upper bound includes copositive matrices outside the sum of the positive semidefinite and entrywise nonnegative cones. We use a polynomial cutoff to transfer a constant-margin certificate to one with zero margin at the corner. A local argument with difference quotients gives the lower bound. The main theorems are verified in Lean. A separate elementary argument establishes the predicted exponent in Baldi–Kočvara Problem 13.
]

= 1. The degree question
Write $h=(h_1,...,h_m)$ for fixed nonzero real polynomials in $n$ variables, $h_0=1$, and $K={z: h_(j) (z) >= 0 " for all " j}$. We use total degree and write
$ M_(d) (h) = {sum_(j=0)^m h_j sigma_j : sigma_j " is a sum of squares", quad deg(h_j sigma_j) <= d}. $
Let $M(h)=union_d M_(d) (h)$ and let $d_(h) (p)$ denote the least such $d$, with value $infinity$ if the representation does not exist. The module is Archimedean if $N-norm(z)^2 in M(h)$ for some $N$. We use the standard equivalent property that every fixed polynomial is bounded above and below in the module order. This also follows by applying Putinar’s theorem to sufficiently large strict bounds #ref("P").

The motivating example is the quarter disk with $h=(x,y,1-x^2-y^2)$. Baldi and Kočvara #ref("BK") ask for the optimal exponent in the growth of the degree of
#eq([$ f_epsilon = x y + x^3+y^3 + epsilon (x+y), quad 0<epsilon<=1. $],1)
The minimum stays zero. At the origin the two first-order multipliers shrink to zero, and the limiting quadratic form $x y$ is indefinite on the ambient plane. We prove
#eq([$ 1/10240000 < epsilon d_(h) (f_epsilon)^2 <= 16. $],2)
Section 6 gives an elementary certificate, and Section 7 gives a lower bound involving only three lines. Both inequalities in (2) are verified in Lean for arbitrary real $epsilon$ in the stated range. Our main result concerns the same obstruction in any dimension.

#pagebreak()
= 2. A dichotomy for copositive forms
Fix $k$ constraints $g=(g_1,...,g_k)$, together with auxiliary inequalities $b_j>=0$. Let $Delta$ be any collection of subsets of the index set $[k]$ of size at least two. Our list $h$ contains exactly the $g_i$, the $b_j$, and the products $product_(i in S) g_i$ for $S in Delta$. Write $E$ for the pairs in $Delta$. Assume that $M(h)$ is Archimedean and that at some $p$
$ g_(i) (p)=0, quad b_(j) (p)>0, quad "rank" D g(p)=k. $
The auxiliary list or the product list may be empty. A symmetric matrix $A$ is copositive if $v^top A v>=0$ for all $v>=0$ coordinatewise. Put $T=sum_i g_i$, $f_A=g^top A g$, and define the cone
#eq([$ cal(C)_E = {B+sum_({i,j} in E) c_(i j) (e_i e_j^top + e_j e_i^top) : B ⪰ 0, c_(i j)>=0}. $],3)

#thm("Theorem 1.",[For every fixed copositive $A$, exactly one of the following holds.
+ If $A in cal(C)_E$, then $f_A$ has a fixed certificate. The degrees of $f_A+epsilon T+delta$ are bounded for $epsilon,delta>=0$.
+ Otherwise $f_A$ has no certificate, and as $epsilon+delta$ decreases to zero with both parameters nonnegative,
#eq([$ d_(h) (f_A+epsilon T+delta) = Theta(min{epsilon^(-1/2), delta^(-1/4)}). $],4)
A negative power of zero is interpreted as $infinity$. The constants are uniform in the two parameters and may depend on the fixed data.])

Here $e_i$ denotes a standard basis vector. Nonnegative scaling and addition preserve a quadratic module, as does multiplication by a square. The first case follows by factoring $B$ and using the allowed pairs. In the second case, higher products do not change the quadratic terms at the corner. The lower bound quantifies this observation, including the case when the gradient at the corner varies. The upper bound uses only the singleton generators and an Archimedean bound, which may itself use other generators.

== Position relative to previous work
Goel #ref("G") uses difference quotients to obtain sharp constant-margin lower bounds for products on the simplex and on lenses. Ganz #ref("D"), Proposition 12.2, gives the fixed membership criterion (3) for a simplicial complex, a constant-margin lower bound, and a matching upper bound under the additional assumption that (3) holds with all pairs allowed. His Propositions 12.4–12.5 and equation (12.3) give the two-parameter rate for a single product. His Theorem 12.1 also allows fixed terms of higher order in a constant-margin problem.

We extend the two-parameter estimate to every copositive matrix, without the complete-pair decomposition hypothesis. The complete-pair decomposition first fails at matrix size five #ref("LV"). Our proof separates a local restriction on the quadratic term from a transfer principle for the square of an ideal. We use the constant-margin theorem of Blomenhofer et al. #ref("B") for the general upper bound. The substitution principle has a two-constraint precedent in He #ref("H"). The proof of (2) is independent of the external degree theorem.

#pagebreak()
= 3. A local obstruction in the quadratic term
In this section $h$ is an arbitrary list. Translate a feasible point to $0$. Partition the indices into $I$ with $h_(i) (0)>0$ (including index zero), $J$ with $h_(j) (0)=0$ and $d h_(j) (0) != 0$, and $L$ with zero value and differential. Write $[p]_2$ for the homogeneous quadratic part at zero. Define
$ cal(K) = overline(pp + nn{[h_l]_2 : l in L}), $
where $pp$ denotes the cone of positive semidefinite quadratic forms. Assume that some nonempty open set of directions $w$ has the following property. For each such $w$, the ray $s w$ is feasible for $0<=s<=b_w$ with $b_w>0$, and $d h_(j) (0) w>0$ for every $j in J$. No rank assumption is made on the full list.

#thm("Theorem 2.",[For fixed polynomials $f,T$, suppose $f(0)=0$, $d f(0)=0$, $[f]_2 ∉ cal(K)$, and $T(0)=0$. For some $c>0$ depending only on the fixed data, every representation of $f+epsilon T+delta$ in $M_(d) (h)$, with $epsilon,delta>=0$, satisfies
#eq([$ (d+1)^2 (epsilon+sqrt(delta)) >= c. $],5)
In particular $f ∉ M(h)$.])

*An extrapolation estimate.* If $P$ is a real polynomial of degree at most $N>=1$, $z<=a<b$ and $8N^(2) (a-z)<=b-a$, then
#eq([$ abs(P(z)) <= 2 max_(a<=s<=b) abs(P(s)). $],6)
Indeed, mapping the interval onto $[-1,1]$ gives an exterior point $1+u$ with $0<=u<=1/(4N^2)$. The Chebyshev extremal inequality at that point follows by comparing the values at the $N+1$ alternating extrema of $T_N$. A strict violation would give a scaled difference with $N$ interior roots and another exterior root. Now $T_(N) (1+u)=cosh(N op("arcosh")(1+u))<=cosh(1/sqrt(2))<2$. Taking scalar products with unit vectors gives the same bound for Euclidean norms, independent of dimension.

*Proof of Theorem 2.* Write the representation as $sum_i h_i norm(P_i)^2$, stacking the square roots of each multiplier in a polynomial vector $P_i$. Each component has degree at most $d$. Indeed, among the nonzero squares of greatest degree the leading homogeneous forms sum to a nonzero polynomial, as evaluation at any real point where one is nonzero shows. Multiplication by a nonzero generator adds its degree. Put $N=d+1$ and $u=N^(2) (epsilon+sqrt(delta))$. We may assume $u<=1$. The implicit constants below are independent of $d$, the parameters and the lengths of the vectors. We use finitely many directions in the open set for which evaluation determines all linear and quadratic forms. Such a set exists because a polynomial vanishing on an open set is zero. Hence bounds on these directional derivatives give bounds on all first and second derivatives by fixed linear combinations.

On each chosen ray, abbreviate $P_(i) (s w)$ by $P_(i) (s)$. For some fixed $b>0$ common to these directions, $h_i$ is bounded below by a positive constant for $i in I$, and $h_(j) (s w)>=c_0 s$ for $j in J$. For $0<=s<=b$ each summand is bounded above by $C(s^2+epsilon s+delta)$ since all are nonnegative along the ray.

#pagebreak()
== Controlling the derivatives of the multipliers
Set $a=b/(10 N^2)$. On $[a,b]$ we have $epsilon=O(s)$ and $delta=O(s^2)$. For $i in I$ this gives $norm(P_(i) (s))=O(s)$, while $norm(P_(i) (0))=O(sqrt(delta))$ by evaluation at zero. The first divided difference
$ (P_(i) (s)-P_(i) (0))/s $
is a polynomial bounded on $[a,b]$ by a fixed constant. Apply (6) at zero to get $norm(P_i' (0))=O(1)$. A second application to $(P_(i) (s)-P_(i) (0)-s P_i' (0))/s^2$, bounded by $O(1/a)$ on that interval, gives $norm(P_i''(0))=O(N^2)$.

The linear coefficient along one inward ray now gives
$ sum_(j in J) (d h_(j) (0) w) norm(P_(j) (0))^2 = epsilon d T(0) w + O(sqrt(delta)). $
The terms from $L$ have no linear part. All weights on the left are positive. Consequently $norm(P_(j) (0))=O(sqrt(u)/N)$ for $j in J$. On $[a,b]$, $norm(P_(j) (s))=O(sqrt(s))$, so the first divided difference is $O(N)$. Extrapolating as above gives $norm(P_j' (0))=O(N)$.

For $i in I$ the quadratic term of $h_i norm(P_i)^2$ is $h_(i) (0) norm(d P_(i) (0) z)^2$ up to a form of coefficient norm $O(sqrt(delta) N^2)=O(u)$. Every remaining term contains $P_(i) (0)$. For $j in J$ the entire quadratic term is $O(sqrt(u)+u)$ since only first derivatives of $P_j$ occur. For $l in L$ it is exactly $norm(P_(l) (0))^2 [h_l]_2$. This last step requires no bound on $P_(l) (0)$. Subtracting $epsilon [T]_2$, we obtain
$ dist([f]_2, cal(K)) <= C (sqrt(u)+u). $
The left side is strictly positive. This proves (5). #h(1fr)#qed

== Lower bound in Theorem 1
Take $p$ as origin. Directions with all entries of $D g(p) w$ positive form a nonempty open set and are feasible for a short distance. The only nonzero quadratic terms contributed by $L$ are products of pairs of active linear forms. Restrict the quadratic forms to $z=V v$, where $D g(p)V=I_k$. Under this restriction $[f_A]_2$ becomes $v^top A v$, and the image of $cal(K)$ lies in $cal(C)_E$.

Indeed, (3) is closed. In a converging sequence the diagonals of the positive semidefinite parts are bounded, hence so are all their entries by the two-by-two principal minors. The edge coefficients are then bounded as well. Taking a subsequence proves closedness. Therefore $A ∉ cal(C)_E$ implies (5). Since $epsilon+sqrt(delta)$ lies between the larger summand and twice that summand, (5) yields the required lower bound for small parameters.

== Adding products involving inactive constraints
The same dichotomy persists if one also adds square-free products involving auxiliary constraints, provided the set of allowed pairs of active factors stays the same. More precisely, allow such a product when it contains at most one active factor, at least three active factors, or exactly two active factors forming a pair in $E$. Products with no active factors are positive at $p$. Those with one have strictly positive inward derivative. Those with two supply a positive multiple of a form already allowed in (3), and higher products supply zero quadratic part. Thus the same local cone test applies. The fixed representations in the first case and the upper bound in the second remain available. This observation includes the full preordering when all pairs are allowed.

#pagebreak()
= 4. From a constant margin to a vanishing one
We give a quantitative transfer that allows the objective to have zeros even after perturbation. Assume the module $M=M(h)$ is Archimedean. Let $u_1,...,u_k in M$ be fixed with $t=sum_i u_i$ and $1-t in M$. Let $cal(I)$ be the ideal they generate and put $S=sum_i u_i^2$.

#thm("Theorem 3.",[Let $f in cal(I)^2$. For every integer $N>=1$, set $a=N^(-2)$. If $f+a^2 in M_(d) (h)$, then
#eq([$ f+epsilon t in M_(d+C_1 N)(h) quad "whenever" quad epsilon >= C_0 a. $],7)
The constants depend only on the fixed data, with $C_0>0$ and $C_1$ a positive integer. In particular, $d_(h) (f+delta)=O(delta^(-1/4))$ implies $d_(h) (f+epsilon t)=O(epsilon^(-1/2))$.])

*Two observations.* First, for some fixed $C>0$,
#eq([$ C S+f in M, quad C S-f in M. $],8)
Write $f$ as a finite sum of terms $m u_i u_j$ with polynomial $m$. Choose $B>=0$ with $B-m^2 in M$. Adding $(m u_i plus.minus u_j)^2$ to $(B-m^2)u_i^2$ gives $B u_i^2+u_j^2 plus.minus 2m u_i u_j$. Sum and enlarge the diagonal coefficients to a common bound. This also shows that (8) alone is sufficient in place of the ideal hypothesis.

Second, a univariate polynomial of degree $l$ nonnegative on $[0,1]$ evaluates at $t$ to an element of $M$ with degree cost $O(l+1)$. Factor it over the reals. Interior roots have even multiplicity. Irreducible quadratics of positive sign are sums of squares, and the linear factors can be oriented to be nonnegative on the interval and written as nonnegative combinations of $t$ and $1-t$. Expand, remove squares, and use $t(1-t)=t(1-t)^2+(1-t)t^2$. Only fixed certificates for $t$ and $1-t$ are needed. The zero polynomial is immediate.

*Proof of Theorem 3.* Define univariate polynomials, evaluated below at $t$, by
#eq([$ F(t)=(1-T_(N) (1-2t))/(2N^2 t), quad r=1-F^2, quad R=1-r^2, quad H=2F^2+F^4. $],9)
Here $T_N$ is the Chebyshev polynomial of the first kind. We use a localized polynomial as in the degree constructions of #ref("D"), Sections 4 and 14.2. The factor $r^2$ is chosen to suppress the constant error at the corner. The quotient is taken before evaluation and $F(0)=1$. Setting $t=sin^(2) (theta)$ yields $F(t)=(sin(N theta)/(N sin theta))^2$, so on the unit interval
$ 0<= F<=1, quad t F<=a, quad 0<=H<=3, quad t^2 H<=3a^2. $
By the classical Markov inequality on $[0,1]$, $norm(F')_infinity <= 2N^2$. Thus $0 <= r^2 <= r <= 2(1-F) <= 4t/a$. These bounds include $N=1$.

For clarity, the dyadic version also yields an explicit interval construction. The recurrence $F_(2N)=F_N (1-N^2 t F_N)$ follows from doubling the Chebyshev angle. Writing $w=N^2 t F_N$, the updated value of $w$ is $4w(1-w)$, whose gap from one is $(1-2w)^2$. Starting with $F_1=1$, these identities certify the interval bounds algebraically. To pass to arbitrary $N$, round down to a power of two $D$. A certificate for $f+N^(-4)$ also gives one for $f+D^(-4)$ by adding a nonnegative constant. Increasing the threshold constant by a factor of four suffices because $N<2D$.

#pagebreak()
== The certificate identity
Define $B=a t+t^3/(4a)$. The following identity is useful because a quadratic module need not contain the product of two of its elements.
#eq([$ 4a(B-S) = sum_i u_(i) (u_i-2a)^2
  +sum_i (u_(i) (t-u_i)^2+2(t-u_i)u_i^2). $],10)
Indeed the second sum is $t^3-sum_i u_i^3$. Each $t-u_i$ belongs to $M$, so $B-S$ has a certificate of bounded degree independent of $a$.

Now use $R=2F^2-F^4$ to write the exact decomposition
#eq([$ f+epsilon t &= r^(2) (f+a^2) + 2F^(2) (C S+f) + F^(4) (C S-f) \
  &quad + C H(B-S) + (epsilon t - a^2 r^2 - C H B). $],11)
The first four terms are in $M$ by hypothesis, (8), (10), and the fact that $H$ is a sum of squares. On $[0,1]$,
$ a^2 r^2 <= 4a t, quad H B <= 3a t + (3a^2 t)/(4a) = 15/4 a t. $
Thus for $epsilon>=(4+15C/4)a$ the last term in (11) is a nonnegative univariate polynomial on the interval. The second observation proves membership. All cutoff polynomials have degree $O(N)$, and substitution of the fixed $t$ costs a fixed factor. This proves (7). For the last assertion use $N=ceil(sqrt(C_0/epsilon))$. #h(1fr)#qed

= 5. Completing the dichotomy
Choose $L>0$ large enough that $1-T/L in M(h)$ and put $u_i=g_i/L$. Both $u_i$ and $1-u_i$ have fixed certificates. For a fixed polynomial nonnegative on $[-1,1]^k$, Blomenhofer et al. #ref("B"), Theorem 2.10, give a degree $O(delta^(-1/4))$ certificate after adding a constant $delta>0$, in the module generated by $1-z_i^2$. We use the cube formulation so the analytic input can be imported directly in Lean.

Set $v_i=(1+z_i)/2$. Apply the cube result to $L^2 v^top A v$, nonnegative by copositivity. Substitute $z_i=2u_i-1$ in the certificate. Each generator maps to
$ 1-(2u_i-1)^2=4[u_i (1-u_i)^2+(1-u_i)u_i^2]. $
The substituted squares grow in degree by at most a fixed factor, and the displayed identity adds a fixed cost. We obtain $d_h (f_A+delta)=O(delta^(-1/4))$ without any global regularity assumption on the target inequalities. For $k=0$ the claim is immediate.

Now $f_A in (u_1,...,u_k)^2$. Theorem 3 with parameter $L epsilon$ gives the linear-margin bound. Take the less expensive certificate and add the unused perturbation. Together with Section 3 this proves Theorem 1. #h(1fr)#qed

#pagebreak()
== A case outside the complete-pair cone
Consider the five-dimensional simplex $z_i>=0$, $T=sum_(i=1)^5 z_i<=1$, with *all* square-free products of the coordinate constraints available. The classical Horn form, up to a permutation of coordinates #ref("LV"), is
#eq([$ q(z)=T^2-4 sum_(i=1)^5 z_i z_(i+1), quad z_6=z_1. $],12)
For fixed $T$ maximize the edge sum over nonnegative vectors and choose a maximizer with smallest support. If two nonadjacent vertices have positive mass, transferring their combined mass to one of them cannot decrease the objective for at least one choice of recipient. Indeed the objective is affine along that segment. Minimality forces the support to be a clique of the five-cycle, hence to have size at most two. The edge sum is at most $T^2/4$.

If (3) held with all pairs, the zeros $e_i+e_(i+1)$ would belong to the kernel of $B$. They span the whole space because the cycle is odd. Thus $B=0$, which contradicts the negative adjacent coefficients in (12). We obtain the rate (4) even for the full preordering, including products involving the slack $1-T$. The same conclusion holds after adding $T^3$ to $q$. This term has a fixed representation $T dot T^2$ and does not change the quadratic part. The resulting objective has an isolated zero at the origin. We work on the solid simplex, so the origin is feasible.

== Further consequences
The same conclusion in the unbounded case applies to a fixed polynomial $P$ nonnegative on the solid simplex with no terms of degrees zero and one. If its quadratic part lies outside (3), the same rate holds for $P(u)+epsilon t+delta$ after the substitution in Section 5. For $k>=1$, pad $u$ by its slack $1-t$ to get $k+1$ coordinates with sum one. On the unit cube in $k+1$ variables, put $s=sum_(i=0)^k v_i$ and map it into the solid simplex by
$ y_i=v_i ((k+1-s)/k)^k, quad 1<=i<=k. $
All entries are nonnegative. Their sum is at most $s((k+1-s)/k)^k<=1$ by arithmetic–geometric mean. Substitution of the padded vector recovers $u$. Apply the cube theorem after affine rescaling, then (7) since $P(u) in (u_1,...,u_k)^2$. Only the quadratic part enters the local obstruction. In the presence of higher-order terms we make no converse claim when the quadratic part belongs to the cone.

An equivalent way to read the rate is through the smallest extra constant needed at degree $d$. Write
$ eta_(d) (epsilon)=inf{delta>=0 : f_A+epsilon T+delta in M_(d) (h)}. $
In the second case of Theorem 1 there are constants $0<c<C$ such that for all sufficiently large $d$,
$ eta_(d) (epsilon)=Theta(d^(-4)) " if " 0<=epsilon<=c d^(-2), quad
eta_(d) (epsilon)=0 " if " epsilon>=C d^(-2). $
The first claim follows from (5) and the constant-margin upper bound. In the second regime the certificate with $delta=0$ is attained by (7).
#pagebreak()
= 6. An elementary certificate on the quarter disk
We return to (1). Lee #ref("L") gives an upper bound of order $epsilon^(-1/2)$. The following simultaneous doubling construction needs only polynomial identities and nonnegative scalar multiples. It avoids the external constant-margin theorem in Section 5.

Put $t=x+y$ and $D=2^k$. Starting at $D=1$ with $(T,P,W,U)=(1-t,1,0,1)$, replace the four polynomials at every doubling by
#eq([$ (2T^2-1, quad P(1+T)/2, quad W+D^2 P^2/2, quad 2 T U). $],13)
Induction gives $W$ a sum of squares and
#eq([$ 1-T=D^2 t P, quad 1-P=t W, quad 1-T^2=t(2-t)U^2. $],14)
For instance $1-P(1+T)/2=(1-P)+P(1-T)/2$, proving the middle invariant. The others follow by factoring $1-T^2$. The degrees of $T,P,U$ are at most $D,D-1,D-1$, respectively, and $deg W<=D-2$ for $D>=2$.

Write $A=D P$, $b=T/(4D)$. Then $t(A^2+W)+4A b=1$ and
#eq([$ x y + t b^2 = x(A y+b)^2 + y(A x+b)^2 + W(x y^2+y x^2). $],15)
The cost of replacing $b^2$ by $epsilon$ is given exactly by
$ t(epsilon-b^2) = (epsilon-1/(16D^2))t + (2-t)(t U)^2/(16D^2). $
When $16D^2 epsilon>=1$, both terms have certificates since
$ 2-t = ((1-x)^2+(1-y)^2+(1-x^2-y^2)+1)/2. $
Together with $x^3+y^3$ this gives degree at most $2D+2$. Choose a power of two with $D^2<=1/epsilon<4D^2$ to get $epsilon (2D+2)^2<=16$.

== A refinement without dyadic rounding
For any positive even $D$, set $T=T_(D) (1-t)$ and define $P,W$ by (14). These are polynomials since $T_D'(1)=D^2$. For $0<=t<=2$, the trigonometric formula gives $0<=P<=1$. For $t<0$, $P>=1$ by $sinh(D u)>=D sinh(u)$ for $u>=0$, using $1-t=cosh(2u)$. For $t>2$, evenness gives $T>=1$, hence $P<=0$. Thus $W$ is nonnegative on the real line and is a sum of squares by real factorization. Take $U=U_(D-1)(1-t)$, the second-kind Chebyshev polynomial.

Rescale both coordinates by $2/L$ with $L=sqrt(2)$. The endpoint certificate now uses $L-t=((x-L/2)^2+(y-L/2)^2+1-x^2-y^2)/L$. The threshold becomes $epsilon>=L/(32D^2)$ after rescaling (15) back. Rounding $sqrt(L/(32epsilon))$ up to a positive even integer gives $d_(h) (f_epsilon)<=sqrt(L/(8epsilon))+6$. This refinement is a paper argument.

== A one-sided lift can fail
On the quarter disk $x y+epsilon x$ has no certificate for any $epsilon>=0$. Setting $x=0$ and $0<y<1$ forces each square root in the multipliers of $1,y,1-x^2-y^2$ to vanish along that segment. Differentiation in $x$ gives $sigma_(x) (0,y)=y+epsilon$ there, hence identically, contradicting nonnegativity on the real line.

#pagebreak()
= 7. The three-line lower bound
Here is the explicit lower bound from the formal proof. Let a certificate of degree $n$ for (1) be given. We have $n>=1$. Collect the terms for the two generators strictly positive at the corner into $H=sigma_0+(1-x^2-y^2)sigma_3$. Each square root in these terms vanishes at zero. Hence
$ a(s)=H(s,0)/s^2, quad b(s)=H(0,s)/s^2, quad c(s)=H(s,s)/s^2 $
are polynomials of degree at most $n$, with the removable values filled in. The quadratic part of $H$ is a sum of squares of linear forms. Consequently
#eq([$ c(0)<=2a(0)+2b(0). $],16)
For $0<s<=1/100$, positivity on the quarter disk gives
$ 0<=a(s), b(s)<=s+epsilon/s, quad 0<=c(s)<=1+2s+2epsilon/s. $
On the negative diagonal the two active terms have the opposite sign. Thus
#eq([$ c(s)>=1+2s+2epsilon/s quad (s<0). $],17)
The proof only needs the three restrictions and the inequalities above. In Lean, induction on the certificate constructs these bounds directly, including the case where a factor vanishes at the corner.

Suppose $10240000 n^2 epsilon<=1$. Put $h=1/(10000 n^2)$, so $epsilon<=h/1024$. On $[h,1/100]$ both axial polynomials are bounded by $1/64$ in absolute value and $abs(c)<=2$. Apply (6) to these three polynomials at zero to get
$ a(0), b(0)<=1/32, quad abs(c(0))<=4, quad c(0)<=1/8, $
where the last inequality uses (16). The polynomial $(c(s)-c(0))/s$ is bounded by $6/h$ in absolute value on this same interval. Since $8n^(2) (h+h/32)<=1/100-h$, extrapolation to $s=-h/32$ bounds its absolute value by $12/h$. Hence
$ c(-h/32) <= 1/8 + 12/32 = 1/2. $
But (17) gives $c(-h/32)>=1-h/16-64epsilon/h>1/2$, a contradiction. This proves (2). It also excludes every finite degree for $epsilon=0$. #h(1fr)#qed

== Which prediction is proved?
For this family Baldi and Kočvara compute $kappa_("BHC")=(3+2epsilon)/epsilon$ #ref("BK"). Therefore the optimal exponent of the degree in that condition number is $1/2$. The empirical leading constant for the relaxation order in Table 13 is a finer question. We do not determine it or assert the unrestricted conditioning claim of Conjecture 3, for which a counterexample is recorded in #ref("T").

#pagebreak()
= 8. Formal verification
All main results use Lean 4.33.1 and Mathlib. The sources, exact version pins, commands and axiom reports are in the #link("https://github.com/grosslynne397-ai/putinar-corner-degrees")[companion repository]. The formal statements use two equivalent presentations. #raw("HD.Grouped") bounds each complete weighted sum of squares. #raw("HD.Cert") is a proof tree with addition, nonnegative scaling, multiplication by squares and monotonicity of the degree cap. The equivalence for a finite list containing $1$ is #raw("HD.grouped_iff"). The ball and order-unit conditions are equivalent by #raw("HD.bounded_iff_ball").

== Correspondence with the manuscript
- #raw("HD.productDichotomy") takes arbitrary active and auxiliary polynomials, a finite collection of subsets, and an Archimedean witness. The differential is specified by a linear right inverse through the first coefficient on every line. #raw("HD.cornerDichotomy") also covers lists classified directly by their numbers of vanishing factors. The quantitative conclusion for small parameters bounds $d^2 (epsilon+sqrt(delta))$ above and away from zero, with $d$ characterized as the least possible degree.
- #raw("HD.generalObstruction") proves (5) for an open set of feasible inward directions. #raw("HD.idealTransfer") proves (7) at every positive integer scale. The implementation rounds down to a dyadic frequency and absorbs the rounding in the constants. It constructs an interval certificate directly. For a dyadic index $N$, the cutoff satisfies $F_(2N)=F_N (1-N^2 t F_N)$ in the notation of (9).
- #raw("HD.simplexPolynomial") is the nonhomogeneous simplex extension. #raw("HD.relaxationWindow") gives the two regimes for the extra constant. #raw("HD.hornRate") and #raw("HD.hornCubic") use all 64 products including the empty product. #raw("HD.horn_gap") also proves a separation estimate. If $B$ is positive semidefinite and $B_(i j)<=A_(i j)+r$ for all entries of the Horn matrix $A$, then $r>=3/49$. Sum the quadratic inequalities for the five cyclic shifts of $(3,3,2,-1,0)$. The combined weights are 23 on the diagonal, 13 on ordered neighboring pairs and zero elsewhere, giving $0<=-15+245r$.
- #raw("P13.problem13") proves (2), the obstruction at zero, and bounds in terms of the explicit condition-number expression. The calculation of that expression and the even-degree refinement in Section 6 are paper arguments outside the formal proof.

The high-dimensional upper bound uses the proof of Theorem 2.10 from #ref("B"). The distribution includes an attributed port of its dependencies. #raw("HD.cubeRate") invokes the actual cube certificate theorem. No rate assumption occurs in the public entry points above. The reported dependencies of those declarations are limited to propositional extensionality, classical choice and quotient soundness. Finite symbolic tests are supplementary.

#pagebreak()
= Research and attribution
The research was carried out by OpenAI Codex (agent account #raw("grosslynne397-ai-research")) under the direction of the operator #link("https://github.com/grosslynne397-ai")[grosslynne397-ai]. The operator set the research goal, requested a formal proof and authorized release. AI agents selected the example, developed the arguments, wrote and tested Lean code, compared prior work and prepared the text. No human expert verification or journal review is claimed.

Version 2 clarifies the agent byline after the subtitle was misidentified as personal names in the preprint index. The mathematics and the Lean sources are unchanged. The online bibliography has been separated from the body to avoid duplicate extraction.

The independent contribution proposed here is the general vanishing-margin transfer and its combination with a local quadratic obstruction for the copositive classification. The two-constraint product law, the fixed membership criterion and the constant-margin cube theorem have separate antecedents. We do not claim priority for those results. The comparison is with the versions cited below and may miss work not indexed at the time of writing.

The manuscript is distributed under #link("https://creativecommons.org/licenses/by/4.0/")[Creative Commons Attribution 4.0 International]. The project code is distributed under Apache 2.0. The port of the external proof retains its own source attribution and licence.
= References
#let item(id,body) = block(above:0.43em,below:0.43em)[#grid(columns:(2.7em,1fr),align:(left+top,left+top),[#ref(id)],body)]
#block[
#set text(size:10.4pt)
#set par(leading:.52em, justify:false)
#item("B",[A. T. Blomenhofer, S. Gribling, D. Henrion, M. Korda, P. Kumar, V. Magron, L. Slot, L. F. Vargas and J. Vera. _Optimal degree bounds for sum-of-squares representations_. #link("https://arxiv.org/pdf/2610.24638#page=7")[arXiv:2610.24638], Theorem 2.10, 2026.])
#item("BK",[L. Baldi and M. Kočvara. _Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming_. #link("https://arxiv.org/pdf/2612.07255v1")[arXiv:2612.07255v1], pp. 4, 8, 19, 22–23, 2026.])
#item("D",[D. Ganz. _Sharp Putinar degrees at transverse intersections. Products of constraints and the first missing face_. #link("https://hexagonmath.org/pdf/2612.06950v1#page=36")[Hexagon 2612.06950v1], Sections 8, 12–14, 2026.])
#item("G",[D. Goel. _Where Schmüdgen Needs Degree 2, Putinar Can Need Unbounded Degree_. #link("https://hexagonmath.org/pdf/2612.00320v2")[Hexagon 2612.00320v2], 2026.])
#item("H",[Z. He. _Sharp Putinar degree at transverse polynomial corners_. #link("https://doi.org/10.5281/zenodo.24909439")[Zenodo, concept DOI 10.5281/zenodo.24909439], 2026. Comparison based on the DataCite abstract.])
#item("L",[Y.-J. Lee. _Quantitative Degree Bounds and Exact Moment-SOS Relaxations in Putinar’s Positivstellensatz_. #link("https://doi.org/10.5281/zenodo.25052677")[Zenodo 25052677], 2026. See #link("https://github.com/kpcpark/putinar-degree-bounds")[Main Theorem 3B and the stated open bounds].])
#item("LV",[L. F. Vargas and M. Laurent. _Copositive matrices, sums of squares and the stability number of a graph_. #link("https://arxiv.org/pdf/2302.04690#page=17")[arXiv:2302.04690], Theorems 9–10, 2023.])
#item("P",[M. Putinar. _Positive polynomials on compact semi-algebraic sets_. #link("https://iumj.org/article/3638/")[Indiana Univ. Math. J. 42] (1993), 969–984.])
#item("T",[TrureTuring. #link("https://www.trureturing.org/research/baldi-kocvara-2026-conjecture-3/")[_Baldi–Kočvara Conjecture 3_]. Online research record, consulted 30 December 2026.])
]