#set document(
  title: "Beyond Reveal-or-Randomize: Contiguous-Power Extremal Geometry, Non-Uniform Frontiers, and the Sharp Shannon Breakdown of Approximate Local Differential Privacy",
  author: "Christopher J. Hamilton",
)
#set page(
  paper: "us-letter",
  margin: (x: 0.78in, y: 0.70in),
  numbering: "1",
)
#set text(font: "Liberation Serif", size: 9.5pt, fill: rgb("#111827"))
#set par(justify: true, leading: 0.54em)
#set heading(numbering: "1.1")
#set math.equation(numbering: "(1)")
#show heading.where(level: 1): it => {
  v(0.75em, weak: true)
  text(font: "Liberation Sans", size: 11.5pt, weight: "bold", fill: rgb("#0f172a"), it)
  v(0.30em, weak: true)
}
#show heading.where(level: 2): it => {
  v(0.55em, weak: true)
  text(font: "Liberation Sans", size: 10pt, weight: "bold", fill: rgb("#1e293b"), it)
  v(0.20em, weak: true)
}

#let thmbox(title, body) = block(
  width: 100%,
  inset: (x: 10pt, y: 7.5pt),
  radius: 3pt,
  fill: rgb("#f8fafc"),
  stroke: (left: 2.5pt + rgb("#0b4f6c"), rest: 0.5pt + rgb("#cbd5e1")),
  breakable: true,
)[
  #text(font: "Liberation Sans", weight: "bold", fill: rgb("#0f172a"), title)
  #h(0.35em)
  #body
]

#align(center)[
  #text(font: "Liberation Sans", size: 14.5pt, weight: "bold", fill: rgb("#0f172a"))[
    Beyond Reveal-or-Randomize: Contiguous-Power Extremal Geometry,\
    Non-Uniform Frontiers, and the Sharp Shannon Breakdown of\
    Approximate Local Differential Privacy
  ]
  #v(0.5em)
  #text(size: 10.5pt, weight: "semibold")[Christopher J. Hamilton]
  #v(0.18em)
  #text(size: 8.8pt, fill: rgb("#475569"))[
    Independent Researcher, Tampa, FL, USA · ORCID: 0009-0007-5367-8615 · December 26, 2026
  ]
]

#v(0.55em)
#block(
  width: 100%,
  inset: (x: 13pt, y: 8.5pt),
  fill: rgb("#f1f5f9"),
  radius: 3pt,
)[
  #text(font: "Liberation Sans", size: 9.3pt, weight: "bold")[Abstract.] #h(0.25em)
  #text(size: 9.3pt)[
    We characterize the extremal mechanism geometry of approximate $(epsilon, delta)$-local differential privacy (LDP) for every alphabet size $k >= 2$, privacy ratio $R = e^epsilon > 1$, relaxation $delta in [0, 1]$, and prior $pi in Delta_k$, and establish sharp structural bounds and separation theorems for non-uniform Bayes MAP accuracy and Shannon mutual information. First, generalizing Kairouz--Oh--Viswanath (2016) from pure $epsilon$-LDP to all approximate $(R, delta)$-LDP channels ($R > 1$), we prove that every nonzero channel column decomposes conically into true extreme rays of the pairwise privacy sign-chambers with exact additive pairwise defect, never decreasing any positively homogeneous convex column utility. A nonzero vector $r in RR_(>= 0)^k$ is a true extreme ray if and only if its ratio graph $G_R (r)$ on $op("supp")(r)$ is connected---equivalently, either $|op("supp")(r)| = 1$ (a reveal ray) or its nonzero coordinates form contiguous powers ${c, c R, dots, c R^ell}$ ($ell >= 1$). The exact projective count of extreme rays is $2 F(k) - 2^k + k$ (where $F(k)$ is the $k$-th Fubini ordered Bell number: $F(2..5) = 3, 13, 75, 541$ giving $4, 21, 138, 1055$ rays; the combinatorial encoding count is Lean-verified and linked to rays via the text bijection and C99 BFS enumeration for $k <= 5$), reducing to $2^k - 2$ pure staircases at $delta = 0$. Second, we establish the exact closed-form $delta$-extension and primal-dual closure for arbitrary-prior Bayes MAP guessing accuracy across all $k >= 2, R >= 1, delta in [0, 1]$. Third, for uniform-prior Shannon mutual information, we prove in Lean a per-column inequality showing that every two-tier-plus-zeros column ($ell <= 1$ with erasures) satisfies $H(p) >= (1 - z/(k - 1)) H_"pure" (k, R)$ unconditionally for all $k >= 2, R >= 1$, yielding as a channel-level corollary that multi-tier contiguous-power staircases ($ell >= 2$) are strictly necessary to surpass Reveal-or-Randomize. Fourth, we prove that Reveal-or-Randomize fails strictly for Shannon mutual information: under the uniform prior, for every $k >= 10$ at explicit integer $R = k(k - 8)$ and every $delta in (0, 1)$ (with small but strictly positive gains of $2.44 times 10^(-6)$ to $1.50 times 10^(-4)$ nats along $R = k(k - 8)$, peaking at $1.81 times 10^(-4)$ nats at $k = 10, R = 14$, while uniform $3 <= k <= 9$ remains open); and under non-uniform priors, for every $k >= 3$ there exists a prior $pi in Delta_k$ at $R = 10$ beating every pure-plus-reveal mixture for every $delta in (0, 1)$ via an explicit rational $1/1800$ ternary witness at $pi = (1/25, 8/25, 16/25)$ (dual-proved gain $> 2.7817 times 10^(-4)$ nats; lifted to $k >= 4$ by zero-mass padding), establishing the exact non-uniform critical threshold $k_"nonunif"^* = 3$. All core theorems (18 public theorems, 10 `rfl` definition locks, 10 headline signature locks) are verified unconditionally in pure-kernel Lean 4.33.1 (2,118 lines, zero `sorry`, standard axioms only), cross-checked by 80-digit `flint.arb`, a blind standalone GNU C99 verifier, and 5 dual Z3 5.4.1 / cvc5 1.1.2 SMT proofs.
  ]
]

= Introduction and Overview

In local differential privacy (LDP), a user holding a discrete secret $X in {1, dots, k}$ with prior distribution $pi in Delta_k$ releases a randomized output $Y$ through a stochastic channel $W = (W_(i, y))$ ($W_(i, y) >= 0$, $sum_y W_(i, y) = 1$). Under approximate $(epsilon, delta)$-LDP with $R = e^epsilon >= 1$ and $delta in [0, 1]$, every ordered pair $i != j$ satisfies the hockey-stick divergence constraint
$
  D_R (W_i || W_j) = sum_y max(0, W_(i, y) - R W_(j, y)) <= delta.
$ <eq:aldp>
For pure $epsilon$-LDP ($delta = 0$), Kairouz, Oh, and Viswanath (KOV) @kov2016 proved that maximizing any convex column-additive utility over pure channels reduces to a linear program over the $2^k - 2$ non-constant two-level staircase extreme rays in ${c, c R}^k$, and Wang et al. @wang2016 established that uniform-prior Shannon mutual information is maximized by symmetric $m$-subset randomized response. The hockey-stick divergence formulation @eq:aldp connects directly to $E_gamma$-contraction and strong data processing inequalities for LDP @asoodeh2021 @zamanlooy2023. Recently, Hamilton @hamilton2026collision proved that under approximate $(R, delta)$-LDP, uniform-prior posterior collision probability ($sum_i p_i^2$) obeys the exact affine Reveal-Mixture Law $(1 - delta) C_k (R) + delta$ across every $k >= 2, R >= 1, delta in [0, 1]$, even though approximate-LDP channels at $k >= 3$ need not decompose into pure-LDP mixtures.

A natural foundational question immediately arises: *does the Reveal-or-Randomize frontier extend from quadratic collision to Shannon mutual information and arbitrary non-uniform priors, and what is the exact extremal mechanism geometry when $delta > 0$?*

We establish a sharp structural dichotomy across these regimes (leaving exact uniform optima for $3 <= k <= 9$ and general $delta > 0$ open):
1. *Contiguous-Power Extremal Geometry (Theorem 1).* When $delta > 0$ and $R > 1$, the linearity chambers of @eq:aldp unlock multi-tier staircases whose nonzero entries span contiguous powers ${c, c R, dots, c R^ell}$. The exact count of projective true extreme rays jumps from KOV's $2^k - 2$ to $2 F(k) - 2^k + k$ (Fubini numbers $F(k)$), governed combinatorially by connectedness of the ratio graph $G_R (r)$ (closely related in log coordinates to Stanley's semiorder hyperplane arrangement @stanley1996).
2. *Exact Non-Uniform Bayes MAP Extension (Theorem 2).* For Bayes $0$--$1$ MAP guessing accuracy (where the pure $delta = 0$ case connects to @alvim2011 and @kalantari2018), the exact affine Reveal-Mixture Law holds for every prior $pi in Delta_k$, every $k >= 2$, every $R >= 1$, and every $delta in [0, 1]$, with an explicit primal-dual algebraic closure covering both $R > 1$ and $R = 1$.
3. *Strict Necessity of Three Positive Tiers (Theorem 3).* Under the uniform prior, every two-tier-plus-zeros column ($a$ entries of $R$, $b$ entries of $1$, $z$ zeros) satisfies $H(p) >= (1 - z/(k - 1)) H_"pure" (k, R)$ unconditionally for all $k >= 2$ and all $R >= 1$. Hence surpassing Reveal-or-Randomize for Shannon mutual information *strictly requires* at least three positive probability tiers ($ell >= 2$).
4. *Sharp Shannon Mutual-Information Breakdown (Theorem 4).* Using three-tier contiguous-power staircases $(R^2, R, dots, R, 1)$, Reveal-or-Randomize fails strictly for Shannon mutual information for *every* uniform alphabet $k >= 10$ at explicit integer $R = k(k - 8)$ and *every* $delta in (0, 1)$, and for *every* $k >= 3$ there exists a non-uniform prior $pi in Delta_k$ (at $R = 10$, via an explicit rational $1/1800$ ternary mechanism on $pi = (1/25, 8/25, 16/25)$ and zero-mass padding for $k >= 4$) that strictly beats every pure-plus-reveal mixture for *every* $delta in (0, 1)$. Combined with KOV's binary canonical Blackwell dominance at $k = 2$ @kov2015 @kov2017 (formalized as a self-contained prerequisite lemma), this establishes the exact sharp non-uniform alphabet threshold $k_"nonunif"^* = 3$.

= Preliminaries and Core Summary

#figure(
  table(
    columns: (0.7in, 1.5in, 1fr),
    inset: 4.5pt,
    stroke: none,
    fill: (_, row) => if row == 0 { rgb("#f1f5f9") } else { white },
    table.hline(stroke: 1pt + rgb("#0f172a")),
    [*Result*], [*Regime*], [*Headline Exact Law or Separation*],
    table.hline(stroke: 0.7pt + rgb("#0f172a")),
    [Theorem 1], [$k >= 2, R > 1, delta in [0, 1]$], [Contiguous-power conical decomposition; $2 F(k) - 2^k + k$ rays (`4, 21, 138, 1055`, encoding count in Lean).],
    table.hline(stroke: 0.4pt + rgb("#cbd5e1")),
    [Theorem 2], [$k >= 2, R >= 1$, all $pi in Delta_k$], [Exact non-uniform Bayes MAP reveal-mixture frontier $delta + (1 - delta) V_0 (pi, R)$.],
    table.hline(stroke: 0.4pt + rgb("#cbd5e1")),
    [Theorem 3], [Uniform $k >= 2, R >= 1$], [Per-column 2-tier-plus-zeros bound $H(p) >= (1 - z/(k-1)) H_"pure" (k, R)$ (channel corollary: $ell >= 2$ necessary).],
    table.hline(stroke: 0.4pt + rgb("#cbd5e1")),
    [Theorem 4], [Uniform $k >= 10$; Non-unif. $k >= 3$], [Shannon MI strictly beats Reveal-or-Randomize for every $delta in (0, 1)$ (at $R = k(k-8)$ uniform; some prior at $R = 10$, sharp $k_"nonunif"^* = 3$).],
    table.hline(stroke: 1pt + rgb("#0f172a")),
  ),
  caption: [Summary of the four core theorems formalized unconditionally in Lean 4.33.1.],
) <tbl:summary>

Throughout, $k >= 2$ denotes the input alphabet size, $pi : op("Fin") k -> RR$ is a prior ($pi_i >= 0, sum_i pi_i = 1$), $W : op("Fin") k -> op("Fin") m -> RR$ is a channel ($W_(i, y) >= 0, sum_y W_(i, y) = 1$), and $R >= 1, delta in [0, 1]$. For each column $w_y = (W_(1, y), dots, W_(k, y))$, the pairwise defect is $op("pairDefect")(R, W, i, j) = sum_y max(0, W_(i, y) - R W_(j, y))$. Pure $(R, 0)$-LDP is the specialization $delta = 0$. Using natural logarithms with $0 ln 0 = 0$ via $eta(x) = -x ln x$:
$
  H(pi) = sum_(i=1)^k eta(pi_i), quad
  H(X | Y_W) = sum_y (sum_(i=1)^k eta(pi_i W_(i, y)) - eta(sum_(i=1)^k pi_i W_(i, y))), quad
  I(X; Y_W) = H(pi) - H(X | Y_W).
$
A column utility $Psi : RR_(>= 0)^k -> RR$ is *positively homogeneous and subadditive* (equivalently positively homogeneous and convex) whenever $Psi(c w) = c Psi(w)$ for $c >= 0$ and $Psi(u + v) <= Psi(u) + Psi(v)$. Writing $(pi dot.o w)_i = pi_i w_i$, this framework directly covers Shannon mutual information ($Psi(w) = -H_"mass" (pi dot.o w)$), all Csiszár $f$-divergences, Tsallis-$q$ posterior utilities, collision probability ($q = 2$), and Bayes MAP accuracy ($Psi(w) = max_i pi_i w_i$), and covers Arimoto and Sibson Rényi-$alpha$ utilities up to monotone scalar transformation.

For uniform prior $u_k = (1/k, dots, 1/k)$, the symmetric $m$-subset pure staircase ($1 <= m < k$) attains conditional entropy
$
  H_m (k, R) = ln(m R + k - m) - (m R ln R)/(m R + k - m), quad
  H_"pure" (k, R) = min_(1 <= m < k) H_m (k, R), quad
  I_"pure" (k, R) = ln k - H_"pure" (k, R).
$

= Contiguous-Power Extremal Geometry

For $R > 1$ and nonzero $r in RR_(>= 0)^k$, let $op("supp")(r) = {i : r_i > 0}$ and define the undirected *ratio graph* $G_R (r)$ on $op("supp")(r)$ with edge $i tilde j$ whenever $r_i = R r_j$ or $r_j = R r_i$. We call $r$ a *contiguous-power extreme ray* if either $|op("supp")(r)| = 1$ (a reveal ray $c e_i$, $c > 0$) or there exist $c > 0$, $ell >= 1$, and a surjection $op("lvl") : op("supp")(r) -> {0, 1, dots, ell}$ such that $r_i = c R^(op("lvl")(i))$ on $op("supp")(r)$ and $r_i = 0$ outside.

#thmbox("Theorem 1 (Contiguous-Power Staircase Classification, R > 1).")[
  Let $k >= 2$ and $R > 1$.
  + *(Connectedness & Extremality)* A nonzero vector $r in RR_(>= 0)^k$ is a contiguous-power extreme ray if and only if $G_R (r)$ is connected on $op("supp")(r)$. Moreover, every such ray is extreme in its privacy linearity chamber: if $r = u + v$ ($u, v >= 0$) satisfies $max(0, r_i - R r_j) = max(0, u_i - R u_j) + max(0, v_i - R v_j)$ for all $i, j$, then $u$ and $v$ are nonnegative scalar multiples of $r$.
  + *(Exact Conical Decomposition)* Every nonzero column $w in RR_(>= 0)^k$ admits a finite positive conical combination $w = sum_t alpha_t r_t$ ($alpha_t > 0$) of contiguous-power extreme rays $r_t$ with *exact additive pairwise privacy defect*:
    $
      forall i, j in {1, dots, k}, quad max(0, w_i - R w_j) = sum_t alpha_t max(0, r_(t, i) - R r_(t, j)).
    $
  + *(Utility Dominance & Pure-LDP Recovery)* For any positively homogeneous subadditive column utility $Psi$ and any $(R, delta)$-LDP channel $W$, there exists a finite $(R, delta)$-LDP channel $W'$ whose nonzero columns are contiguous-power extreme rays with $sum_y Psi(w_y) <= sum_(y') Psi(w'_(y'))$. At $delta = 0$, every surviving ray has full support and $ell = 1$, recovering Kairouz--Oh--Viswanath @kov2016.
  + *(Exact Projective Ray Count)* For all $k >= 1$, the number of projective contiguous-power extreme rays is
    $
      N_"ext" (k) = 2 F(k) - 2^k + k,
    $
    where $F(k)$ is the $k$-th Fubini ordered Bell number ($F(0) = 1$, $F(n) = sum_(j=1)^n binom(n, j) F(n - j)$). In particular, $F(2..5) = 3, 13, 75, 541$ yields $N_"ext" (2..5) = 4, 21, 138, 1055$, whereas non-constant pure staircases ($delta = 0$) count $2^k - 2 = 2, 6, 14, 30$.
]

*Proof idea.* We prove part (2) constructively by lexicographic strong induction on $(|op("supp")(w)|, c(G_R (w)))$, where $c(G_R (w))$ is the number of connected components of $G_R (w)$. If $c = 1$, $w$ is already an extreme ray. Otherwise pick a connected component $C subset.neq op("supp")(w)$ and let $d = w|_C$. Along $w(t) = w + t d$, let $t_- in [-1, 0)$ be the largest nonpositive step hitting either $t = -1$ (shrinking support) or a cross-component ratio equality $w_i (1 + t) = R w_j$ or $w_j = R w_i (1 + t)$ (merging two components). If a positive collision $t_+ > 0$ exists, then $w$ is a convex combination of $w(t_-)$ and $w(t_+)$ inside the same pairwise sign chamber, strictly decreasing the induction measure on both terms. If no positive collision exists, then $w_i > R w_j$ for every $i in C, j in.not C$, so $w = w(t_-) + (-t_-) d$ stays in the same sign chamber with exact additive defect, merging components in $w(t_-)$ and strictly shrinking support in $d$. For part (4), summing over nonempty supports $s subset.eq [k]$ gives $k$ reveal rays plus $sum_(|s| >= 2) (F(|s|) - 1) = sum_(j=0)^k binom(k, j) F(j) - 2^k + k = 2 F(k) - 2^k + k$ by the Fubini identity; in Lean 4.33.1, `extremeRayCount_eq` proves this formula on the canonical nested-support pattern encoding `extremePatterns k`, while the bijection with projective `IsContiguousPowerRay` equivalence classes is given by the connectedness equivalence above (and independently cross-checked by first-principles BFS enumeration in C99 for $k <= 5$). Note that at $R = 1$, the ratio graph degenerates and the ray count becomes $2^k - 1$; Theorem 1 therefore restricts explicitly to $R > 1$. As shown in @fig:rays, the extreme-ray count grows superexponentially relative to KOV's pure staircases.

#figure(
  image("../figures/fig1_ray_growth_and_shannon_separation.pdf", width: 100%),
  caption: [*(A)* Exponential-vs-superexponential growth of approximate $(epsilon, delta)$-LDP projective extreme rays $2 F(k) - 2^k + k$ compared with KOV pure $epsilon$-LDP rays $2^k - 2$. *(B)* Uniform Shannon mutual-information gain of the explicit 3-tier staircase $(R^2, R, dots, R, 1)$ over Reveal-or-Randomize at $R = k(k - 8)$ for $k = 10..40$ (proved positive for every $k >= 10$), alongside the peak $k = 10, R = 14$ gain ($+1.81 times 10^(-4)$ nats) and the $k = 9$ negative ceiling across all 502 patterns.],
) <fig:rays>

= Bayes MAP Frontier

For any sorted prior $pi_1 >= pi_2 >= dots >= pi_k >= 0$ ($sum_i pi_i = 1$), the posterior Bayes MAP guessing accuracy of a channel $W$ is $op("MAP")(pi, W) = sum_y max_i (pi_i W_(i, y))$. While the pure $delta = 0$ Bayes risk problem has precedent in prior-dependent randomized response @alvim2011 @kalantari2018, we give a complete unified $delta$-extension valid for all $R >= 1$ and $delta in [0, 1]$ with an explicit closed-form primal-dual certificate.

#thmbox("Theorem 2 (Non-Uniform Bayes MAP Reveal-Mixture Law, R >= 1).")[
  For every $k >= 2$, $R >= 1$, $delta in [0, 1]$, and every sorted prior $pi_1 >= dots >= pi_k >= 0$ ($sum_i pi_i = 1$), let
  $
    V_0 (pi, R) = max_(1 <= m <= k) (R sum_(i=1)^m pi_i) / (R + m - 1).
  $
  Then every $(R, delta)$-LDP channel $W$ satisfies
  $
    op("MAP")(pi, W) <= delta + (1 - delta) V_0 (pi, R),
  $
  and equality is attained by an explicit finite $(R, delta)$-LDP channel mixing the pure $m^*$-subset randomized response mechanism (with rows $i > m^*$ mapped uniformly onto ${1, dots, m^*}$) at weight $1 - delta$ and direct revelation at weight $delta$.
]

*Closed-form algebraic dual.* Let $m^*$ attain $V_0$. Orientation is fixed so that $mu_(r, j) >= 0$ multiplies $max(0, W_(r, y) - R W_(j, y))$. At $R = 1$, $V_0 = pi_1$ and setting $lambda_1 = pi_1$, $lambda_j = 0$ ($j > 1$), $mu_(r, 1) = pi_r$ ($r > 1$) yields $lambda_1 w_1 + sum_(r > 1) pi_r max(0, w_r - w_1) >= pi_i w_i$ for every $i$ and $sum lambda + delta sum mu = pi_1 + delta(1 - pi_1)$. For $R > 1$, optimality of $m^*$ against $m^* - 1$ and $m^* + 1$ guarantees $R pi_r >= V_0$ for $r <= m^*$ and $R pi_r <= V_0$ for $r > m^*$ (with $V_0 >= pi_1 >= 1/k > 0$). Setting $lambda_r = (R pi_r - V_0)/(R - 1)$ for $r <= m^*$ ($0$ for $r > m^*$), $mu_(r, j) = lambda_j / R$ for $r, j <= m^*$ ($r != j$), and $mu_(r, j) = (pi_r / V_0) lambda_j$ for $r > m^*, j <= m^*$ gives $sum_i lambda_i = V_0$, $lambda_r + sum_(j != r) mu_(r, j) = pi_r$ for every $r$, and $lambda dot w + sum_(i != j) mu_(i, j) max(0, w_i - R w_j) >= pi_r w_r$ for every $r$ and $w >= 0$.

= Necessity of Three Tiers

Before exhibiting Shannon mutual-information separation, we pinpoint the exact structural regimes where Reveal-or-Randomize *cannot* be beaten.

#thmbox("Theorem 3 (Unconditional Two-Tier Impossibility & Positive Exact Regimes).")[
  + *(Two-Tier-Plus-Zeros Impossibility, all $k >= 2, R >= 1$)* Let a uniform-prior channel column consist of $a >= 1$ entries equal to $R$, $b >= 0$ entries equal to $1$, and $z >= 0$ zeros with $a + b + z = k$. Its permutation-orbit privacy defect is $d = z / (k - 1)$ (independent of $R$), and its conditional entropy satisfies unconditionally (proved in Lean as `two_tier_plus_zeros_never_beats_reveal_mixture`)
    $
      H(a R, b dot 1) = ln(a R + b) - (a R ln R)/(a R + b) >= (1 - z/(k - 1)) H_"pure" (k, R).
    $
    *Channel-level corollary (proved below):* any uniform $(R, delta)$-LDP channel supported solely on two-tier-plus-zeros columns satisfies $I(X; Y_W) <= (1 - delta) I_"pure" (k, R) + delta ln k$; hence at least three positive probability tiers ($ell >= 2$) are strictly necessary to surpass Reveal-or-Randomize.
  + *(Pure-$delta$ Regime, $R = 1$)* For all $k >= 2$, $delta in [0, 1]$, and every $(1, delta)$-LDP channel $W$ under uniform prior, $I(X; Y_W) <= delta ln k$ (proved in Lean), with equality attained by mixing constant output and revelation. (As an unformalized text remark, Dobrushin contraction gives $I(X; Y_W) <= delta H(pi)$ for arbitrary priors.)
  + *(Binary Prerequisite, $k = 2$, citing Kairouz--Oh--Viswanath @kov2015 @kov2017)* For $k = 2$, all $R >= 1$, all $delta in [0, 1]$, every prior $pi in Delta_2$, and every positively homogeneous convex column utility $Psi$, every $(R, delta)$-LDP channel is dominated by the canonical four-output reveal-mixture mechanism. We formalize this self-contained lemma to establish sharpness of $k_"nonunif"^* = 3$ in Theorem 4.
]

*Proof of Part (1).* Fix $a >= 1$ and $R >= 1$, and consider $h(b) = ln(a R + b) - (a R ln R)/(a R + b)$ on $[0, k - a]$. Differentiating twice gives $h''(b) = -(a R + b + 2 a R ln R) / (a R + b)^3 < 0$, so $h$ is strictly concave in $b$. At the left endpoint, $h(0) = ln a >= ((a - 1)/(k - 1)) ln k >= ((a - 1)/(k - 1)) H_"pure" (k, R)$ by concavity of $ln$ on $[1, k]$. At the right endpoint, $h(k - a) = H_a (k, R) >= H_"pure" (k, R)$ (and at $a = k$, $h(0) = ln k >= H_"pure" (k, R)$). Linear interpolation at $theta = b / (k - a)$ yields $(1 - theta)(a - 1)/(k - 1) + theta = (a + b - 1)/(k - 1) = 1 - z/(k - 1)$, closing the per-column inequality for *every* $k >= 2$ and *every* $R >= 1$ without derivative side-conditions. For the channel-level corollary, consider any $(R, delta)$-LDP channel $W$ whose nonzero columns $w_y$ each have $z_y$ zeros and two positive levels in ratio $R$ (mass $M_y = (1/k) sum_i W_(i, y)$, so $sum_y M_y = 1$). Summing pairwise defects over all $k(k - 1)$ ordered pairs gives $sum_(i != j) D_R (W_i || W_j) = sum_y z_y (k M_y) <= k(k - 1) delta$, hence $sum_y M_y (z_y / (k - 1)) <= delta$. Multiplying the per-column inequality by $M_y$ and summing over $y$ immediately yields $H(X | Y_W) >= (1 - delta) H_"pure" (k, R)$, i.e. $I(X; Y_W) <= (1 - delta) I_"pure" (k, R) + delta ln k$.

= Sharp Shannon Breakdown

Combining Theorem 1 (which unlocks three-tier contiguous-power staircases $(R^2, R, dots, R, 1)$) with an exact pure-LDP capacity lower bound, we now prove that Reveal-or-Randomize fails strictly for Shannon mutual information across both uniform and non-uniform priors.

#thmbox("Theorem 4 (Sharp Shannon Mutual-Information Breakdown).")[
  + *(Uniform Pure-LDP Capacity Corollary)* By Theorem 1 at $delta = 0$, every pure $(R, 0)$-LDP channel ($k >= 2, R > 1$) satisfies $H(X | Y_W) >= H_"pure" (k, R)$, recovering Wang et al. @wang2016 as a direct Lean corollary.
  + *(Uniform Infinite-Family Breakdown, every $k >= 10$ and every $delta in (0, 1)$)* For every integer $k >= 10$, set the explicit integer privacy ratio $R = k(k - 8)$. Then for *every* $delta in (0, 1)$, there exists an explicit finite $(R, delta)$-LDP channel $W$ such that
    $
      I(X; Y_W) > (1 - delta) I_"pure" (k, R) + delta ln k.
    $
  + *(Sharp Non-Uniform Breakdown, existential prior at every $k >= 3$ and every $delta in (0, 1)$)* For every integer $k >= 3$ and *every* $delta in (0, 1)$, there exists a non-uniform prior $pi in Delta_k$ and an explicit finite $(10, delta)$-LDP channel $W$ such that for *every* pure $(10, 0)$-LDP channel $U$ (over any finite output alphabet),
    $
      I(X; Y_W) > (1 - delta) I(X; Y_U) + delta H(pi).
    $
    Together with $k = 2$ universality (Theorem 3(3)), this establishes the exact sharp non-uniform critical alphabet threshold $k_"nonunif"^* = 3$.
]

*Uniform construction and proof outline ($k >= 10$).* For $k >= 10$, $n = k - 1$, and $r = k(k - 8)$, let $W_0$ be the $k(k - 1)$-output symmetric three-tier channel whose columns are indexed by ordered pairs $(a, b)$ ($a != b$) with weight $r^2$ at $a$, $1$ at $b$, and $r$ on the remaining $k - 2$ coordinates, normalized by $n S$ where $S = r^2 + (n - 1) r + 1$. Its exact pairwise defect is $delta_0 = r(r - 1)/(n S) in (0, 1)$. First, we prove $H_"pure" (k, r) = H_1 (k, r)$ for all $k >= 10$: the derivative numerator of $m mapsto H_m (k, r)$ increases linearly in $m$ and is already strictly positive at $m = 1$ for all $k >= 11$, while at $k = 10, r = 20$ direct enclosure gives $H_2 - H_1 > 0.0734$ and positive slope for $m >= 2$. Second, exact algebraic cancellation of all leading $ln r$ terms yields
$
  S [(1 - delta_0) H_1 (k, r) - H(X | Y_(W_0))]
  = S ln(1 + (r - 1)/S) - (r(r - 1))/n ln(1 + n/r) - ln r.
$
For all $k >= 12$, elementary alternating Taylor bounds on $ln(1 + x)$ reduce the right-hand side to $> (n - 1)/2 - n/(2 r) - n^2/(3 r) - ln r > 0$, while $k = 10$ ($r = 20$, $S G > 0.00136$) and $k = 11$ ($r = 33$, $S G > 0.188$) close by rational logarithm enclosures in Lean 4.33.1. Mixing $W_0$ with pure $m = 1$ randomized response (for $0 < delta <= delta_0$) or direct revelation (for $delta_0 <= delta < 1$) propagates strict separation to every $delta in (0, 1)$. Exhaustive numerical checks over all 502 permutation-orbit types of contiguous-power patterns at $k = 9$ (symmetric single-orbit channels across both Python and blind C99 over 4,446 interior cases; distinct from the $2 F(9) - 2^9 + 9 = 14,174,019$ labeled rays) yield strictly negative gap ($< -1.08 times 10^(-5)$), empirically suggesting $k^* = 10$ as the sharp uniform threshold (left open for formal proof of $k = 3..9$).

*Ternary non-uniform witness ($k >= 3$).* Take $k = 3$, $pi = (1/25, 8/25, 16/25)$, $R = 10$, and the exact $3 times 7$ rational $(10, 1/10)$-LDP channel
$
  W_0 = 1/1800 mat(
    1130, 135, 135, 200, 200, 0, 0;
    113, 1350, 135, 2, 20, 180, 0;
    113, 135, 1350, 20, 2, 0, 180
  ),
$
whose rows sum to $1$ and whose six ordered pairwise defects all equal $180/1800 = 1/10$ exactly. By Theorem 1 at $delta = 0$, every pure $(10, 0)$-LDP channel decomposes into the six non-constant pure extreme rays ${1, 10}^3 without {(1,1,1), (10,10,10)}$. The explicit rational dual vector $lambda = 10^(-6) (-113886, -171441, -124624)$ strictly dominates all six pure rays (minimum slack $> 1.32 times 10^(-5)$), unconditionally proving $H(X | Y_U) >= 409951/10^6$ for *every* pure $(10, 0)$-LDP channel $U$. Meanwhile $W_0$ achieves $H(X | Y_(W_0)) approx 0.36867772 < (9/10)(409951/10^6) = 0.36895590$, beating every pure-plus-reveal mixture by $approx 2.7818 times 10^(-4)$ nats (strictly $> 2.7817 times 10^(-4)$ nats against the exact dual bound). Convex mixing extends strict separation to every $delta in (0, 1)$, and zero-mass padding (duplicating row 1 with $pi_i = 0$ for $i >= 4$) lifts the existential separation to every $k >= 3$ (extending by continuity in $pi$ to full-support priors). Both the ternary separation curve and the complete regime map across @tbl:summary are summarized in @fig:phase.

#figure(
  image("../figures/fig2_phase_diagram_aldp.pdf", width: 100%),
  caption: [*(A)* Strict Shannon mutual-information advantage over the Reveal-or-Randomize chord across all $delta in (0, 1)$ for the exact $1/1800$ ternary non-uniform channel at $k = 3, R = 10, pi = (1/25, 8/25, 16/25)$. *(B)* Complete verified regime map summarizing where Reveal-or-Randomize holds exactly versus where multi-tier contiguous-power staircases strictly surpass it.],
) <fig:phase>

= Multi-Tier Verification Summary

All mathematical claims are verified across three independent, zero-shared-code verification tiers (Tier K, Tier X1/X2, and Tier S) replayed cleanly from scratch under `env -i` inside an isolated compute slice:

#table(
  columns: (0.58in, 2.22in, 1fr),
  inset: 4.5pt,
  stroke: none,
  fill: (_, row) => if row == 0 { rgb("#f1f5f9") } else { white },
  table.hline(stroke: 1pt + rgb("#0f172a")),
  [*Tier*], [*Artifact / Tool*], [*Verified Scope & Integrity Checks*],
  table.hline(stroke: 0.7pt + rgb("#0f172a")),
  [Tier K], [Lean 4.33.1 \ #text(size: 7.8pt)[`BeyondRevealMixtureALDP.lean`] (2,118 lines) \ #text(size: 7.8pt)[`LockBeyondRevealMixtureALDP.lean`] (95 lines)], [18 public theorems (16 core + 2 helper theorems) + 10 `rfl` definition locks + 10 headline signature locks compiled with `-DwarningAsError=true`, kernel-replayed, zero `sorry`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only, all divisions explicitly guarded with positive denominators under theorem hypotheses, and 2 rejected negative lock mutants (`NegativeMutant1/2.lean`). Source SHA-256: `927c832e75a3...`.],
  table.hline(stroke: 0.4pt + rgb("#cbd5e1")),
  [Tier X1], [Python `flint.arb` (80-digit interval arithmetic)], [Rigorous 80-digit verification of Fubini/extreme-ray counts ($k = 2..6$), uniform Shannon gain for $k = 10..25, 50, 100, 1000$ at $R = k(k - 8)$ (plus peak $k = 10, R = 14$), and ternary $k = 3$ 6-ray pure dual slacks ($> 1.32 times 10^(-5)$) and strict gap ($> 2.7817 times 10^(-4)$ nats).],
  table.hline(stroke: 0.4pt + rgb("#cbd5e1")),
  [Tier X2], [Blind standalone GNU C99 (`verify_aldp_v7.c`, `-std=c99 -O2 -Wall -Wextra -Werror`)], [First-principles BFS ratio-graph enumeration ($k = 2..5 -> 4, 21, 138, 1055$), 500 priors / 10,000 MAP channels (`max_err = 5.42e-20`), 23,085 two-tier cases, 191 uniform staircases ($k = 10..200$), 4,446 $k = 9$ interior orbit patterns (`max < -1.08e-5`), and exact 64-bit integer ternary $1/1800$ check.],
  table.hline(stroke: 0.4pt + rgb("#cbd5e1")),
  [Tier S], [Dual SMT (`Z3 5.4.1` + `cvc5 1.1.2`)], [5/5 `QF_NRA` algebraic proofs verified `unsat` in both solvers: MAP dual feasibility & identities, pointwise hinge lemma, $R = 1$ boundary dual, two-tier second-derivative concavity, and $k >= 12$ polynomial lower bound.],
  table.hline(stroke: 1pt + rgb("#0f172a")),
)

*Open problems.* Two sharp questions remain open for future formal proof: (i) proving formally that uniform-prior Shannon Reveal-or-Randomize holds for all $3 <= k <= 9$ and all $R >= 1$ (confirming our empirical threshold $k^* = 10$ across all 502 symmetric single-orbit types at $k = 9$), and (ii) settling whether posterior collision probability ($sum_i p_i^2$) obeys the Reveal-Mixture Law universally across all arbitrary non-uniform priors $pi in Delta_k$ (where our exact extreme-ray LP sweeps across $k = 3, 4, 5, 6, 8, 12$ found zero violations).

#bibliography("refs.bib", style: "ieee")
