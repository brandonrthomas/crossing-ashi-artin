# From Crossing to Prime Correlations:  A Conditional Lean Formalization of the Scalar-Comparison Route to Artin Holomorphy and ERH

**Brandon R. Thomas**, assisted by AI systems (see [Use of AI systems](#use-of-ai-systems))  
[brandon.thomas.r@gmail.com](mailto:brandon.thomas.r@gmail.com)  
21 December 2026

## Abstract

We present a conditional Lean 4 formalization, in 99 modules, of a route from a volume comparison stated by OpenAI to Artin holomorphy and the Riemann hypothesis, together with a prose account of the route and of the parts that are not formalized. The hypothesis is the rank-one scalar specialization of the filtered-jet volume comparison in OpenAI's *Absolute spectral height inequalities on the projective line* (ASHI, Theorem 8.4). Assuming it together with classical Artin, Hecke, and rational-zeta inputs, we derive in prose a prime-power shell correlation bound, Artin holomorphy, Dedekind ERH, and a flat-window interval height bound for arbitrary finite Galois extensions $L/\mathbb Q$. The Tier 1 chain of the Lean project proves that the comparison, stated with the actual gamma, finite-contact and discriminant forms of a totally imaginary Galois field, implies the shell bound and the Riemann hypothesis when combined with classical local rules and the rational explicit formula, and implies the regularized Artin holomorphy and GRH statements when classical Artin inputs are added; these inputs are hypotheses of the Lean theorems, not constructions. A further batch proves in Lean, for every number field and with no other hypothesis, that nonnegativity of the corresponding Weil energy on step profiles implies the comparison. The comparison is not a weaker assumption than its conclusion: given the classical inputs, it is equivalent to holomorphy and GRH for the Artin $L$-functions of that field. The mathematics overlaps closely with Baiying Liu's scalar-block, interval, and Laplace arguments (*Hexagon* 2612.02665) and with two papers of Wenxuan Chen (*Hexagon* 2612.02619 and 2612.03294), the second of which proves an equivalence of this kind; we claim no priority for these results, and we compare this account with those papers and with the Alpöge–anonymous collaborator–Claude Lean archive. What is particular to this account is the formalization and some variants of method. The arithmetic construction uses only rank-one scalar output blocks (one retained scalar block per principal copy, with zero finite flags) and unshifted rational carries, bypassing rank-two companions, auxiliary probes, and symmetric-power stability. Disjoint complementary filtrations cancel an uncontrolled mixed energy identically at finite truncation, before any limits; a logarithmic shell upper bound then locates the Artin divisor by Landau's theorem and excludes negative orders via a damped harmonic Laplace test, while a signed explicit formula with an aggregate Artin conductor inequality (valid also at wild primes) gives a second sign test and recovers the flat-window interval coefficient. ASHI Theorem 8.4 is not a Lean theorem here, its proof is not verified here, and this paper does not claim an unconditional Lean proof of Artin holomorphy or ERH.

<a name="sec:intro"></a>

## 1. Introduction and main conditional theorem

Let $L/\mathbb Q$ be finite Galois, $G=\operatorname{Gal}(L/\mathbb Q)$, and $N=|G|$. Write $1_G$ for the group identity and $\mathbf 1$ for the trivial character. Choose an integer $K\ge1$ containing all ramified primes in $[1,K]$. For $p>K$ let $s_p$ be the probability uniform on the arithmetic Frobenius class, and let $a_{p,j}$ be its pushforward by $g\mapsto g^j$. Thus for a nonnegative, bounded measurable, compactly supported profile $F=(F_\tau)_{\tau\in G}$ in the log variable $t$, set

$$
\begin{aligned}
C_j(F)&=\sum_{p>K}\frac{\log p}{p^{j/2}}\sum_{c,\tau}a_{p,j}(c)
\int_{\mathbb R}F_\tau(t)F_{c\tau}(t+j\log p)\,dt,\\
\mathcal P(F)&=\sum_{j\ge1} C_j(F),\qquad
M_0(F)=\sum_\tau\int e^{t/2}F_\tau(t)\,dt,\\
M_-(F)&=\sum_\tau\int e^{-t/2}F_\tau(t)\,dt,\qquad R(F)=M_0(F)M_-(F)/N .
\end{aligned}
$$

These are finite prime-power sums for a fixed compact window. The half-density is $F$; the prime-side height is $f_\tau(t)=e^{t/2}F_\tau(t)$. Translation of all $F_\tau$ by a common amount preserves $\mathcal P$ and $R$. In particular the second power uses the square of the *same* Frobenius element, not a new independent draw.

<a name="thm:main"></a>

**Theorem 1.1 (Main conditional theorem).**

Assume the rank-one scalar specialization (SC) of the filtered-jet volume comparison in OpenAI's *ASHI* Theorem 8.4 (`thm:D`, with Definitions 8.1 and 8.3) in the unit-pivot, unit-determinant case with the local volume rules stated in Section [4](#sec:shell), together with the classical Artin, Hecke, and rational-zeta inputs specified in Section [9](#sec:ledger). For every finite Galois $L/\mathbb Q$:

1. For every nontrivial irreducible $\chi$ of $G$, $L(s,\chi)$ extends to an entire function. All nontrivial zeros of the Artin functions, including the rational trivial factor, lie on $\operatorname{Re}s=1/2$. Here nontrivial refers to the open-strip divisor; the classical boundary and functional equation leave only gamma-forced zeros outside that strip. In particular this gives ERH for Dedekind zeta functions, with their pole at $1$ removed from the assertion about zeros.
1. For any finite list of nonnegative prime-side heights $h_i$ on labeled intervals $[t_i,t_i+\beta_i)$ with labels $\tau_i\in G$, disjoint within each label and with $\beta_i>0$, set $f_\tau(t)=\sum_{i:\,\tau_i=\tau}h_i\mathbf 1_{[t_i,t_i+\beta_i)}(t)$ and $F_\tau(t)=e^{-t/2}f_\tau(t)$. Then the flat-window interval inequality is

   $$
   C_1(F)+C_2(F)-R(F)\le\mathcal P(F)-R(F)
   \le \sum_i h_i^2 e^{-t_i}c_L(\beta_i),
   $$

   where, with $\delta_L=N^{-1}\log|\operatorname{disc} L|$ and Euler's constant $\gamma_{\mathrm E}$,

   $$
   c_L(\beta)=\frac{1-e^{-\beta}}{2}
   \left(\delta_L-\gamma_{\mathrm E}-\log(2\pi)-\log(1-e^{-\beta})
   +\frac{\beta}{e^\beta-1}\right).
   $$

For Theorem [1.1](#thm:main) the only nonclassical hypothesis we take is (SC) in the unit-pivot, unit-determinant case with the stated local rules; the optional rank-one reconstruction sketch in the companion note `paper/stage3f_collapsed_thm84.tex` (and `.md`) is not needed. The derivation uses neither cyclotomic fiber averaging nor the 34-field ambient Arakelov lattice, and we assume no separate RH, ERH, Artin, or carry-positivity hypothesis in this prose derivation. The separate conditional Lean host route has stronger analytic inputs (Section [9](#sec:ledger)).

<a name="rem:strength"></a>

**Remark 1.2 (Strength of the hypothesis).**

The hypothesis (SC) is not weaker than the conclusion. For a fixed totally imaginary Galois field $E$, and given the classical inputs, (SC) for $E$ is equivalent to nonnegativity of the Weil energy $\mathcal W_E$ on real step profiles, and to the statement that the Artin $L$-functions of the nontrivial irreducible characters of $\operatorname{Gal}(E/\mathbb Q)$ are entire and that their zeros and those of $\zeta$ in the open strip lie on the critical line (Corollary [9.4](#cor:strength); compare Theorem 1.1 of Chen ([14](#bib-chenequiv)), which proves the equivalence for a larger and for a smaller family of comparisons). Theorem [1.1](#thm:main) therefore transfers the question to the validity of *ASHI* Theorem 8.4, whose proof we have not verified. It does not reduce the Riemann hypothesis to a weaker statement.

The nonclassical input is a comparison between volumes of *finite* filtered presentations, obtained by specializing *ASHI* Theorem 8.4 to rank-one scalar blocks; the optional companion note sketches what simplifies if one instead reconstructs that specialization from earlier *ASHI* sections. We state the needed comparison and supply the presentation in Section [4](#sec:shell). The unshifted self-energy implication, the needed part of *ASHI* Lemma 9.6, is proved in Section [5](#sec:carry) from a grouped explicit formula and classical zero statistics. We do not use the shifted or mixed cases of that lemma. The shell estimate is weaker than the final interval inequality: the former must work before the signs of the divisor are known, and suffices for a harmonic, not a flat, test. The latter follows after the sign argument. This order prevents circular use of the interval inequality.

### 1.1. How the development lines meet and related work

In the Alpöge–anonymous collaborator–Claude Lean archive ([1](#bib-alpoge)), the crossing lower bound leads to a Euclidean spectral functional, then to the global continuous-rank construction `v746865` [AL](#mod-AL) and a Frobenius read in *project-zeros*. Sutherland's independent checks report that Lean accepts the archive's proofs of all 41 published statements, among them `ArtinHolomorphy`, `DedekindConjecture` and `ExtendedRiemannHypothesis`, from the three standard axioms; whether those statements say what is intended is, as that report notes, a separate question ([1](#bib-alpoge)). The present paper neither uses nor checks those proofs. OpenAI's tensor prices ([3](#bib-adelic), [4](#bib-simultaneous)) use the crossing obstruction and compatible finite-place measurements; its ERH consumer ([5](#bib-erh)) uses an off-line exponent gap in a scalar window argument. That consumer does not, without a new input, resolve signed Artin orders at the critical line. *ASHI* ([2](#bib-ashi)) supplies the joint local comparison that can be used instead of constructing the ambient space. The result is a common proof architecture, not a claim that the two sources have identical implementations or that a scalar price implies the shell bound.

Compare Baiying Liu, *Two alternative proofs of Artin holomorphy and the extended Riemann hypothesis, with applications*, v2, 16 December 2026 ([6](#bib-liu), Theorem 2.1, Section 4 especially (4), and Sections 5–8), and the short companion paper ([16](#bib-liuerh), Theorem 2.1 and Sections 3 and 5–7), which presents the interval inequality, the scalar volume comparison behind it and the two-interval Laplace argument on their own. Liu already uses a scalar-block specialization of *ASHI* and obtains the same interval coefficient; the two-window rational/Laplace and two-phase arguments are closely related. Our presentation uses disjoint complementary descents and replication to cancel a mixed term at finite truncation, unshifted carries, and a logarithmic harmonic test (with mass growing like $\log(1/\epsilon)$ rather than $1/\epsilon$). We compare methods and supply partial Lean formalizations; we do not claim priority for scalar specialization, the interval conclusion, or these analytic strategies, nor use Liu's Artin conclusion as a hypothesis. Liu states that a Lean formalization of that paper is in progress.

Compare also Wenxuan Chen, *Artin holomorphy from a spectral height inequality*, v2, 16 December 2026 ([13](#bib-chen), Theorems 1.1 and 1.2, Proposition 3.1, Section 7 and Appendix A), whose first version precedes Liu's paper. Chen starts from a different comparison, the independent orders theorem (*ASHI* Theorem 10.2) applied to the two coordinate points of the projective line, and obtains a signed inequality for the Frobenius correlations of real profiles with zero label sum. A Laplace argument with triangular weights then locates the zeros and poles and excludes poles on the critical line, and a Lean formalization verifies the core deduction under explicit hypotheses that include the specialized inequality. His Appendix A proves a converse from the explicit formula: for a fixed representation, a linear bound for the triangular prime sums at every frequency is equivalent to the completed $L$-function being entire with its zeros on the critical line. Corollary [9.4](#cor:strength) below is an equivalence of the same kind at an earlier point of the chain: it concerns the comparison hypothesis itself, in the rank-one case of *ASHI* Theorem 8.4, and uses the pivot overlap inequality of Proposition [9.1](#prop:overlap). We do not claim priority for deriving Artin holomorphy from *ASHI*, for a conditional Lean formalization of such a deduction, or for the observation that a correlation bound of this kind is equivalent to its conclusion, and no conclusion of that paper is used here.

Two further papers of Chen appeared while this paper was being completed. *Spectral height inequalities in arbitrary rank*, 16 December 2026 ([15](#bib-chenrank), Theorems 2.1, 8.1 and 9.1), extends the independent orders inequality to filtrations of a space of arbitrary rank and proves a volume comparison for filtered jets whose blocks carry arbitrary semistable filtrations, with the product formula, the arithmetic jet rules and the calibration theorems of *ASHI* Sections 5–7 as inputs. *Spectral height inequalities equivalent to Artin holomorphy and the generalized Riemann hypothesis*, 17 December 2026 ([14](#bib-chenequiv), Theorems 1.1, 2.1 and 9.1, Proposition 2.3), proves for totally imaginary Galois $E$ that the Riemann hypothesis together with holomorphy and GRH for the nontrivial irreducible Artin $L$-functions of $E$ is equivalent to the scalar volume comparison for all permitted packet rows, filtrations, metrics and frame weights, and already to its restriction to a family with three packets per cell. Its Theorem 9.1 writes the right side minus the left side of the comparison as a sum of four terms, two controlled by the explicit formula and two by linear algebra, and the proof contains the pivot overlap inequality, by the same argument with the last nonzero coordinates of the vectors of a subspace. Propositions [9.1](#prop:overlap) and [9.2](#prop:pos) below are thus in substance special cases of that theorem and of the argument in its proof (rational packet rows, standard metrics, leading coefficients $\pm1$), and Corollary [9.4](#cor:strength) is the corresponding case of Chen's Theorem 1.1. His Proposition 2.3 and Theorem 2.1 give, under the condition that the zeros and poles in the open strip lie on the critical line, a detailed proof of the explicit formula that Proposition [9.3](#prop:explicit) only sketches. We obtained these statements independently, on the day on which Chen's paper appeared; that paper was public first, and we claim no priority for them. Neither of the two papers is formalized, by their own statements. What the present paper adds at this point is a Lean proof of Propositions [9.1](#prop:overlap) and [9.2](#prop:pos) (Section [9.3](#sec:tier1)) and the Lean chain from the comparison to the location of zeros.

The archive's own route to Artin holomorphy is described in the exercise sheets compiled by P. D. Nelson ([17](#bib-nelson)); the references in this paragraph are to the version of the sheets that stood until 18 December 2026. Their prime form $\Pi(f)$ and its baseline $\mu_1(f)\mu_0(f)/d$ (ART 2, Definition 2.1.1) are, for $f_\tau=e^{t/2}F_\tau$ and up to the treatment of the primes below the cutoff $K$, the form $\mathcal P(F)$ and the baseline $R(F)$ above. Their Theorem I (ART 2, Theorem 2.3.1) bounds $\Pi(f)$ from above by the baseline plus error terms, for families of translates of staircase profiles that are chosen together with the bound, and ART 4 gives the explicit formula for a correlation under ERH. The shell bound [(1)](#eq:shell) and Liu's interval inequality are bounds of this kind for profiles prescribed in advance, a difference that Liu points out in ([16](#bib-liuerh)). See also W. Nilsson ([18](#bib-nilsson)), who characterizes entire continuation with zeros on the central line, for completed Euler products, by two evaluations of an explicit-formula distribution at each frequency. A deobfuscated source edition of the archive is maintained by M. Devine ([19](#bib-devine)); the reconstruction of the `v746865` core in our library (`S7`, `S8`) uses names of our own and was not compared with that edition, whose symbol map gives this identifier only a placeholder name. On 19 December 2026 the compiler withdrew that version of the exercise sheets, of which a snapshot is kept ([17](#bib-nelson)), and rebuilt the sheets around a rewriting of the archive's proofs in Lean by L. Sernau; the rebuilt sheets, which number their parts differently, and the rewriting were not examined for this paper. On the same day B. Liu posted a paper that presents a complete written proof of Artin's holomorphy conjecture and of the extended Riemann hypothesis for Dedekind zeta functions, following the archive's Lean proof ([21](#bib-liuwritten)), and a companion paper whose aim is to reconstruct the archive's Lean proof of the second statement ([22](#bib-liuwrittenerh)). The two papers have 948 and 1,232 pages, and by the author's comments on the preprint server neither proof uses theory developed by OpenAI. In its Section 1.2 the first paper compares its argument with the proofs of ([6](#bib-liu)) and ([13](#bib-chen)). Both papers appeared after the first public version of this paper (18 December 2026). For this revision an AI system read their abstracts and the introduction of the first; the two papers were not examined further, and this paper was not compared with them.

L. Sernau's rewriting of the archive's proofs is the subject of an exposition ([25](#bib-rubinstein41)), a draft dated 19 December 2026 that was written by an AI system, with readings of the Lean source by two others, under the direction of M. O. Rubinstein. By its account, all of the archive's theorems are proved inside one constructed object, a space of filtrations over a number field that has heights and a product formula, and the proofs of its theorems on $L$-functions imitate Weil's proof of the Riemann hypothesis for curves. An inequality for sums over prime powers ([25](#bib-rubinstein41), (11.2)) takes the place of the inequality of Castelnuovo and Severi. As far as the outline specifies it, this inequality has, after the substitution $\mu=e^t$ and with the functions $e^{-t/2}F_\tau(t)$ as its test functions, a form of the kind of $\mathcal P(F)$ on its left side and, on its right side, the product $M_0(F)M_-(F)$ that occurs in the baseline $R(F)$, with a remainder. For a test function made of two bumps it gives a one-sided bound for a weighted sum over primes; the location of the zeros then follows by Landau's theorem on Laplace transforms of nonnegative functions, and poles of Artin $L$-functions on the critical line are excluded by the positivity of a character. In this outline the conclusion from a one-sided bound is of the kind used in Section [6](#sec:location). The exposition marks each of its claims as a Lean statement, as taken from a comment in the source, or as a reading of its authors. It says that Lean does not check the comments, on which its description of the steps relies, and that by the statement of the rewriting no person has read the proof in full. It cites neither OpenAI's preprints nor the papers of Liu and Chen. Its account of the first step of the construction, a tensor functional that violates the four-point condition of trees, was not compared with the crossing lower bound of Section [2](#sec:carrier). For this revision an AI system read Sections 1–6 and 8–10 of the exposition and its outlines of the three theorems on $L$-functions; nothing in it was checked, and the rewriting itself was not examined.

Under the date 19 December 2026 OpenAI added four preprints to its repository, together with an extension of its Lean library ([24](#bib-oairelease)): on the Birch and Swinnerton-Dyer rank conjecture for elliptic curves over $\mathbb Q$, on the finiteness of Tate–Shafarevich groups of abelian varieties over number fields, on the Riemann hypothesis for elliptic curves over $\mathbb Q$ and their symmetric powers ([23](#bib-oaielliptic)), and on the Tate conjecture for divisors in positive characteristic. By the scope statement of that release, the Lean formalization covers the rank conjecture and proves, as part of that argument, that every zero of the completed $L$-function of an elliptic curve over $\mathbb Q$ has real part $1$; the extension to higher symmetric powers is not part of the formalization ([24](#bib-oairelease)). By its abstract, the third preprint compares a lower bound for an arithmetic degree, given by a global height inequality, with an upper bound given by local intersection estimates at the primes, and obtains from the comparison a cancellation in weighted sums of Frobenius traces; it cites results of ([3](#bib-adelic)), ([4](#bib-simultaneous)) and ([5](#bib-erh)). Its last step is of the kind used in Section [6](#sec:location). A bound in absolute value for sums over prime powers attached to two short intervals ([23](#bib-oaielliptic), Lemma 11.5) gives, for the intervals $(0,h)$ and $(d,d+h)$, a bound uniform in $d$ for a sum over prime powers with the triangular weight $(h-|d-j\log p|)_+$, and the Laplace transform in $d$ then shows that the $L$-function has no zero to the right of the critical line ([23](#bib-oaielliptic), Theorem 11.6). The preprint refers to ([16](#bib-liuerh)) for a related argument and points out a difference, which is also a difference from Section [6](#sec:location): there, as in Liu's paper, the bound is one-sided and a sum over the group is used, while the bound of ([23](#bib-oaielliptic)) holds in absolute value. The $L$-functions are those of an elliptic curve and of its symmetric powers, not Artin $L$-functions. None of the four preprints cites *ASHI* or ([20](#bib-windows)), the release changes none of the preprints cited here, and its scope statement does not mention *ASHI* Theorem 8.4. Nothing that was read for this revision changes what Section [9.4](#sec:status) says about the hypothesis `SC`. The statements of this paper about OpenAI's library refer to the commit named in ([2](#bib-ashi)). In the commit of the release, 24 of the 1,081 modules of the build described in Section [9.4](#sec:status) are modified; the build was not repeated, and the extended library was not examined for counterparts of the results for which the readings described there found none. The release appeared after the first public version of this paper (18 December 2026). For this revision an AI system read the announcement, the scope statement and the list of the files that differ between the two commits, searched the sources of the four preprints for citations of the preprints cited here, and read the introduction and Section 11 of the third preprint; nothing was compiled or checked, and the proofs were not read.

<a name="tab:flow"></a>

**Table 1.** Context interfaces, conditional proof spine, and the two sign tests.

| Interface / Stage | Role and output |
| --- | --- |
| Stage 1, crossing | Context/interface: sign-table lower bound $\longleftrightarrow$ no patch crossing. |
| Stage 2, price | Context/interface: common planar width, scalar comparison, and placed carrier. |
| Stages 3a–3c, join | Context/alternative interfaces: synchronized prime/square host, scalar obstructions, and finite-window $S_3$ clearance. |
| Stages 3d–3f, shell | Proof start for Theorem [1.1](#thm:main): scalar filtered-jet comparison $+$ rational carry limit $\longrightarrow$ shell bound [(1)](#eq:shell). |
| Stage 3e, location | Two windows $+$ Landau and Brauer reflection $\longrightarrow$ open-strip divisor on $\operatorname{Re}s=1/2$. |
| Stages 3d–3e, sign | Harmonic Laplace test or unsmoothed explicit formula. A separate literal adapter feeds the shell bound into the Stage-3a Lean host. |
| Stage 3d, recovery | Nonnegative divisor $+$ aggregate conductor bound $\longrightarrow$ interval bound [(12)](#eq:interval). |
| Tier 1, formal chain | Lean: fixed comparison $+$ local rules $+$ explicit-formula carry $\longrightarrow$ shell bound [(1)](#eq:shell) $\longrightarrow$ RH; with classical Artin records, regularized Artin holomorphy and GRH. Also in Lean: positivity of the fixed energy on steps $\longrightarrow$ fixed comparison (Section [9.3](#sec:tier1)). |

**Formalization status.**

The public Lean 4.37 release contains 99 local modules: the 56 modules forming the exact transitive closure of Stages 1–3f, the conditional Stage-3g number-field Euler-factor transfer, and the de-obfuscated `v746865` core, the 35 Tier 1 modules, and eight modules which prove that positivity of the fixed energy on steps implies the comparison. Theorem [1.1](#thm:main) is a conditional prose implication with external arithmetic and analytic inputs; in Stages 1–3g Lean proves selected algebraic, geometric, and analytic implications rather than Theorem [1.1](#thm:main) or *ASHI* Theorem 8.4 for actual number fields. Stage 3g proves existence and uniqueness of inertia-invariant Artin Euler factors over number fields, and derives the exact regularized Artin holomorphy and GRH statements only from the explicit Stage-3d host, Euler-product transfer to rational models, and (for GRH) the Riemann hypothesis. Tier 1 formalizes part (1) of Theorem [1.1](#thm:main) as an implication: from the comparison with fixed arithmetic forms, the local rules, the rational explicit formula and classical Artin records, all taken as hypotheses, Lean derives the shell bound, Mathlib's Riemann hypothesis and the regularized Artin statements (Section [9.3](#sec:tier1)). The eight further modules prove in Lean, with no hypothesis, the pivot overlap inequality and the implication from positivity of the fixed energy to the comparison (Propositions [9.1](#prop:overlap) and [9.2](#prop:pos)). Section [9](#sec:ledger) gives the exact declaration ledger, types, adversarial strength limitations, the prose/Lean boundary, and the mathematical status of the Tier 1 hypotheses.

<a name="sec:carrier"></a>

## 2. The common geometric–arithmetic carrier (Stages 1–2)

**Formalization status.**

The equivalences and constructors here are promoted: here and below, a *promoted* statement is a declaration of the Lean library of this release, checked by Lean's kernel, as opposed to an argument given in prose. The identification of the source constructions is mathematical and source-level; it does not mean that the ASHI volume theorem or a universal geometric lattice has been proved in this library.

### 2.1. Two presentations of one crossing obstruction

Let $T_w(x_0,x_1,x_2,x_3)=\mathbf 1_{x_0=x_2,\,x_1=x_3}$ on four copies of a set of size $2^w$. On the four-cycle, opposite edges have equal bond widths. In the sign-table convention the widths are $u,w-u$ and the coefficient of a term is $2^{-h}$ with $h\ge0$. The statement `CrossingLowerBound` [A0](#mod-A0) asserts that there are $\delta>0$ and an integer $A\ge0$ such that, for arbitrarily large $w$, no sum of at most $2^{\delta w}$ sign contractions approximates $2^{-Aw}T_w$ modulo $\mathbb Z$ to accuracy $2^{-2Aw}$.

In the patch convention the widths are $u,v$ with $u+v\le w$; coefficients are $2^e$ and integer table entries and exponents obey $|e|\le Cw$, $|a|\le 2^{Cw}$. Its approximation is to $T_w$ modulo $2^{Aw}\mathbb Z$, with error $2^{-Aw}$. The rule permits $2^{\lfloor w/D\rfloor}$ terms and asks for such approximations eventually, for every $A$ and $D>0$, with a height constant $C$ depending on both. We use `PatchCrossing.NoCrossing` for the external class `NoCrossing` [O0](#mod-O0), which negates that rule.

**Proposition 2.1 (Exact equivalence).**

The sign-table lower bound is equivalent to patch no-crossing, with the quantifiers and moduli just specified.

*Proof.*

Zero-pad the shorter bonds so that the widths sum to $w$. An integer in a table is a sum of at most $Cw+1$ signed bit layers. After expanding the four tables and dividing by $2^{Aw}$, discard every integral dyadic term into the pointwise integer residue. The remaining terms meet the sign convention, using at most $(Cw+1)^4$ terms per patch term. Choose $1/D<\delta/2$ so that the polynomial factor is eventually at most $2^{\delta w/2}$. This contradicts a cofinal lower bound if the patch rule holds.

Conversely, negation of the lower bound gives sign approximations eventually at precision parameter $A+1$ with exponent $\delta=1/(2D)$. Multiply by $2^{(A+1)w}$. The residue is now a multiple of $2^{Aw}$. Each unscaled numerator is bounded by $2^{2w}$ from the number of bond choices. Replace terms with $h>(2A+5)w$ by zero: their total error after scaling is at most $2^{-(A+1)w}$, using at most $2^w$ terms. Adding the original scaled error still gives at most $2^{-Aw}$ for $w\ge1$. The retained heights satisfy the patch bound and the term count meets $2^{\lfloor w/D\rfloor}$ eventually. This proves the rule when the lower bound fails.
$\square$

The promoted comparison is `crossingLowerBound_iff_oaiNoCrossing` [A1](#mod-A1), between the sign predicate and the local exact translation `OaiNoCrossing` [A1](#mod-A1); the upstream Lean class is cited separately, not claimed to be imported by that module.

### 2.2. Scalar endgames and what they require

One route is Murty's primitive-factor criterion ([7](#bib-murty)). Suppose a signed product of primitive factors has integer multiplicity vector $v$, and its Gram evaluation tends to $1$ on samples on which $v^*Gv\ge c\sum_i v_i^2$ for a fixed $c>1/2$. The two conditions must be available jointly: if $\sum v_i^2\ge2$, then a sufficiently accurate sample would have $v^*Gv>1+\epsilon$. Nonzero degree excludes $v=0$, and positive degrees select $v=+e_i$, not $-e_i$. With continuation and matching of that primitive factor this gives entirety. For $r$ factors, diagonals tending to $1$ and off-diagonal bounds $\eta$ give a lower bound approaching $1-(r-1)\eta$ by $2|v_iv_j|\le |v_i|^2+|v_j|^2$. The promoted conservative $A_5$ gate uses $r\le35$ and $\eta<1/68$. The formal ports are `MurtyGram.integer_mass_le_one_of_joint` [A2](#mod-A2), `MurtyGram.coercive_of_entry_bounds` [A2](#mod-A2), `MurtyGram.a5_integer_mass_le_one` [A2](#mod-A2) and `artin_of_primitive_mass` [A2](#mod-A2). They do not construct the primitive-factor Gram samples from the observed scalar zeta factorizations.

The other route detects positivity of a Hermitian class kernel on $G$ via its quadratic form on $\mathbb C^G$. A positive semidefinite matrix $(\theta(gh^{-1}))_{g,h}$ is the Gram matrix of at most $N$-dimensional orbit data: take its Gram space modulo the null space, then use simultaneous translations preserving the matrix. Conversely an orbit Gram is positive. This is `isPosDef_iff_finite_host` [A2](#mod-A2), with the orbit interface `MinimalEquivariantHost` [A2](#mod-A2). The finite-error smooth and step gates measure how closely that positive form matches the analytic kernel on negative-order witnesses, not how closely a scalar mean matches the trivial block. Their quadratic thresholds are used in Sections [3](#sec:join) and [7](#sec:poles).

### 2.3. Planar width and height readout

For a nonempty finite set of placed sites $y_v\in\mathbb R^2$, define $h_y(u)=\max_v\langle y_v,u\rangle$. Let $M_y$ be its circular mean and $G_y$ its expectation at a standard two-dimensional Gaussian. Polar coordinates give independent uniform direction and Rayleigh radius of mean $\sqrt{\pi/2}$. Cauchy's perimeter formula, with the segment understood by continuity, gives the Crofton half-perimeter $C_y=\frac12\int_0^{2\pi}h_y(\cos\theta,\sin\theta)\,d\theta$. With width zero by convention for no sites, the normalization is

$$
G_y=\sqrt{\pi/2}\,M_y,\qquad W_{\mathrm{OAI}}=\sqrt{2\pi}\,G_y=\pi M_y=C_y.
$$

The factor $\sqrt{2\pi}$ is already in the OpenAI width; adding it again would break even the segment test. See `gaussianWidth_eq_circleMean` [B1](#mod-B1), `oaiWidth_eq_supIntegral` [B1](#mod-B1) and `oaiWidth_image_eq_crofton` [B1](#mod-B1). The placed tensor comparison uses additivity under tensor product and monotonicity under restriction. The cold price gives a Euclidean flat by `OaiColdPrice.toEuclideanFlat` [B1](#mod-B1); the exact sitewise translation of rational restrictions is for distinct sites. Coincident sites merge kernels and are not interchangeable with separate vertex restrictions, as in `coincident_kernel_not_vertex_restriction` [B1](#mod-B1). The positive-width binary direct sum has log price $\max(a,b)+w\log(1+e^{-|a-b|/w})$, not $\max(a,b)$ at finite $w$ (`softBinary_eq_max_add` [B1](#mod-B1)).

Here is the scalar comparison used downstream. Fix a coefficient-field embedding of a number field $K'$ and a scale $\lambda>0$. At $v\mid p$ use weight $[K'_v:\mathbb Q_p]/[K':\mathbb Q]$ and absolute value extending $|p|_p=p^{-1}$, raised to $\lambda$ in the warm sample. Let $\ell_v(T,\omega)$ be this weight times the cold minus warm log price of a nonzero integral placed tensor $T$. It is nonnegative. With one embedding $\sigma$ per infinite place and multiplicities $n_\sigma=1,2$ at real and complex places, respectively, the budget is

$$
\operatorname{budget}(T)=\frac{\lambda}{[K':\mathbb Q]}
\sum_\sigma n_\sigma\log\!\sqrt{\sum_x|\sigma(T_x)|^2}.
$$

The product-formula existence premise `OaiColdPriceExistsPF` [B2](#mod-B2) says, in particular, that for a finite set of places and a test tensor, one can choose warm samples with total loss at most this budget. Positivity, tensor inequalities and the finite-set comparison give a *single* positive normalized linear mean $m$ on bounded sample functions such that

$$
0\le m\!\left(\sum_{v\in S}\ell_v(T,\cdot)\right)\le \operatorname{budget}(T)
\qquad\text{for every }(T,S).
$$

One way to see the mean step is to test finite positive linear combinations of slack functions $\operatorname{budget}(T)-\sum_{v\in S}\ell_v(T,\cdot)$. For rational coefficients use the tensor product with integral multiplicities at the union of the place sets. Nonnegative losses let the individual place sets be restricted back. Approximate real coefficients using boundedness; the resulting sup-nonnegativity on the slack cone gives a positive extension from constants by the linear separation/extension theorem. This proves simultaneous feasibility as a mean, not the existence of one sample in the intersection. The scalar system combines test indices by tensor product and *intersection* of their truncations, so the local superadditivity is in the correct direction. The relevant declarations are `exists_simultaneous_loss_bound_all_finsets` [BM](#mod-BM), `scalarSystem_of_oaiColdPrice` [B2](#mod-B2) and `ScalarPriceSystem` [BU](#mod-BU). Comparison with the minimal Liouville flat is conditional on matching the local reads (and, in the converse, translating failure into an integral congruence witness); see `liouville_comparison_of_pf` [B2](#mod-B2) and `productFormulaAt_of_liouville` [B2](#mod-B2). The conditions are not automatic identifications of the sample spaces.

### 2.4. A nonzero common test and the geometric compression

On `CommonPlacedCarrier` [B2](#mod-B2) mark one coefficient of an actual finite placed tensor with $2^n$, all others zero, and use that coefficient for the geometric integral column. Tensoring adds exponents and transports the mark. The warm deficit is $n\log 2$ at $2$ and zero at all other finite places. On the geometric side the same column gives the dyadic colength, and the archimedean budget also equals $n\log 2$. Thus at $n=1$ neither constructor is a zero-price comparison. They have the same tensor operation, budget and finite-truncation losses in the same scalar system type (`common_both` [B2](#mod-B2), `common_test_nontrivial` [B2](#mod-B2)). This is a shared carrier on the indicated marked arrays, not a general equality of the two geometries on all arrays.

The geometric source can itself be compressed. The rational local core consists of the ranked module space, a filtration map, the action, its rank invariance and filtration equivariance, the chain/Gram compatibility, and the power law. With the separately stored product law one recovers disjoint additivity and normality; the rational core does not store them again. The global record still includes integral and residue structures and a product formula. This explains the relation between `MinimalV746865` [S8](#mod-S8), `LocalCoreSeven` [S7](#mod-S7), `MinimalV746865Seven` [S7](#mod-S7) and `MinimalV746865Seven.globalEquiv` [S7](#mod-S7). Seven is the rational *local* field count, not the number of fields of the entire global object. The shell construction below goes further: it does not build even this compressed global object.

<a name="sec:join"></a>

## 3. Joint reads, obstructions, and finite clearance (Stages 3a–3c)

**Formalization status.**

The interfaces, algebraic obstructions and certificate implications in this section are promoted. The finite-prime costs are audited numerical instances, not a Lean theorem about every rational prime or a cofinal realization. The eventual arithmetic comparison is a prose argument using ASHI in Section [4](#sec:shell).

### 3.1. The exact correlation interface

A packet consists of a supported BV half-density on $[0,T]$, a scale $1\le u_0\le T$, and unmodulated mass $B=u_0\log(1+T/u_0)$ for the target envelope $u_0/(u_0+t)$. The smooth gate uses cofinally large $B$, profile energy $O(u_0)$ and a Fourier-shape error at most $\mathrm{tol}\,B^2$ in the shifted spectral energy, on the *same* packet as the bound $C_1+C_2-R\le(\kappa+\mathrm{tol})B^2$. Cofinal means that for each positive tolerance and each lower bound for $B$ such a packet exists, with fixed prime cutoff and energy constant. This is the content of `TwoSlotPacket` [P1](#mod-P1) and `CofinalPackets` [P1](#mod-P1).

The read certificate has three calibrated observations $S_p,N_p,J_p$ with two baselines $m_p,h_p$. If $C_p$ is the local prime-plus-square read, then

$$
C_p+m_p\le S_p+e_p,\qquad h_p\le N_p+e_p,\qquad J_p\le m_p+h_p+e_p
\quad\Longrightarrow\quad C_p\le S_p+N_p-J_p+3e_p.
$$

A filler mass $m_{\mathrm{fill}}$ and rate $\lambda$ with $N\lambda\le M_0+m_{\mathrm{fill}}$ give $\lambda M_-\le R+m_{\mathrm{fill}}M_-/N$. A recovery charge dominates the last term up to error; if some of the rate is allocated to a split-prime credit, that coefficient is charged and recovered once. The global bill is bounded by a simultaneous column budget, at most $\lambda M_-+(\kappa+\mathrm{tol})B^2$ after fees. Subtraction of the uniform term therefore has coefficient exactly one. This is the algebra of `CorrelationReads` [P2](#mod-P2), `WindowComparison.centered` [P2](#mod-P2) and `PackedReadComparison.centered` [P2](#mod-P2).

**Proposition 3.1 (Minimal host as a certificate format).**

For the smooth gate, `MinimalCorrelationHost` [P2](#mod-P2) is equivalent to `CofinalPackets` [P1](#mod-P1); it is a lighter certificate than an ambient lattice, not a weaker numerical hypothesis.

*Proof.*

In one direction use the preceding ledger, as in `MinimalCorrelationHost.toPackets` [P2](#mod-P2). For the converse keep the packet and take its local read as $S_p$, with all other local reads and all fees zero. Use zero filler and $\lambda=M_0/N$. The bill and budget both equal $C_1+C_2$, and the column inequality is exactly the given centered bound. This proves the converse at general $\kappa$ (the converse construction is recorded here in prose, not as a separate Lean declaration in the promoted file). The zero-excess instance ($\kappa=0$, with read rate $\lambda=M_0/N$) is the readout employed in Section [7](#sec:poles).
$\square$

A geometric realization may supply the host instead. Given a Frobenius-matched lattice readout with controlled columns, the one transport-plan product formula bounds the restricted cost; `ArakelovPacket.restrictedCost_le` [BU](#mod-BU) and `GaloisRealization.project` [P2](#mod-P2) give the projection. The matching is an additional hypothesis, not inferred from the seven-field core alone. The capstones `artin_of_host` [P2](#mod-P2) and `artin_step_of_host` [P2](#mod-P2) consume this host and the analytic data in `ArtinInput` [P1](#mod-P1). For an admissible smooth target with signal parameter $m$ the strict gate is $\kappa<m/4$. A matrix coefficient in dimension $d$ gives $m=N/d^2$ by Schur orthogonality. The step gate with the stipulated perturbation allowance is $\kappa<3N/(16d_{\max}^2)$. The loss allowance is part of the theorem, not an additional margin to add to that threshold.

### 3.2. What the scalar view forgets

On one common uniform bit let the first slot take $0$ and $2B$ equally; let the second take the same values in either the same or opposite alignment. Both unary laws, including all unary test expectations, and the scalar price system can be held fixed. The two products have means $2B^2$ and $0$, while the product of means is $B^2$. Broadcast to the group labels and multiply the centered moment by $N/4$. The two values are $+NB^2/4$ and $-NB^2/4$. A scalar estimator cannot have uniform error smaller than $NB^2/4$, and a common upper bound must allow the positive value. In particular the radius on $A_5$ is $15B^2$. The declaration is `scalar_view_separation` [P2](#mod-P2), not a no-go for genuinely joint tensor tests. Even a fixed pointwise minimum can fail to distinguish the products: translate the second slot up enough to make the minimum the first slot in both couplings, which does not change their covariance (`shiftedMin_eq` [P2](#mod-P2)).

The scale $N/4$ is that of the unsigned square continuum: the delay $2\log p$ carries half the continuum density of $\log p$, and the ordered triangle integrates to $B^2/2$. This gives $NB^2/4$; actual square correlations still depend on the square pushforward and the chosen modulation. In particular one must not treat the unsigned leading term as a uniform asymptotic for modulated profiles at height zero. See `square_triangle` [P1](#mod-P1) and `TwoSlotPacket.squareContinuum_sixty` [P1](#mod-P1). Arithmetic Frobenius iteration on a Kronecker pair twists both legs in the same residue ring (`residue_frobenius_tensor` [P1](#mod-P1)); squaring does not improve the congruence to one modulo $p^2$, as $3^4\not\equiv3\pmod 4$ already shows.

### 3.3. Four obstructions in finite models

There is a local read that works. The integral contact matrix

$$
\begin{pmatrix}p&a-b\\ b-a&1\end{pmatrix},\qquad \det=p+(a-b)^2,
$$

has rank loss modulo $p$ exactly at equal addresses. The contracted minor, unlike an uncontracted one-site array with a unit entry, sees the colength loss. A common marker cancels in a signed difference of signal, neutral and joint reads. This can be checked at both powers for $p=7$ in the splitting field of $x^3-2$: the residue algebra of a cubic factor is $\mathbb F_7[z]/(z^3-2)$, and the twists are a rotation and its square. See `placedContact_blind` [J1](#mod-J1), `signed_determinantLoss` [J1](#mod-J1), `tag7_power_one` [J2](#mod-J2) and `tag7_power_two` [J2](#mod-J2). Local success alone leaves four distinct problems:

1. *All pairs.* In the $S_3$ address product, 6 of $6^2$ pairs match; even the 30 nonmatches cost at least $\log p$ in the exterior archimedean determinant. This implementation pays at least six times the matched leading exterior cost, apart from the split charge. Recovery of the matched term leaves a positive excess at its original scale (`full_pair_excess_floor` [J2](#mod-J2)).
1. *One unchanged scalar packet.* Feeding a single unchanged scalar packet back into its own scalar block yields $C\le R+(C-R+\mathrm{leaf})$, equivalent to $0\le\mathrm{leaf}$. The cancellation gives no upper bound on $C-R$ (`scalar_volume_cancels` [J1](#mod-J1), `one_packet` [G1](#mod-G1)). This tautology is specific to an unchanged packet; multi-row triangularized presentations routing distinct input packets into rank-one scalar output blocks at different slots do not cancel (`two_packet_obstruction` [G1](#mod-G1), `strict_nonidentity` [G1](#mod-G1)), as used in Section [4](#sec:shell).
1. *Abelian fiber averaging.* On each coset of $A_3\subset S_3$ the standard rotation coefficient has zero average, by $1+\omega+\omega^2=0$ for a primitive cube root $\omega$. Its square transport is informative before averaging, but the abelian quotient kills the coefficient (`rotation_fiber_zero` [J2](#mod-J2)). On $A_5$ the abelianization is trivial, so the average kills every nontrivial entry space. This is why we never replace the signal by cyclotomic fiber averages.
1. *Many equal shares on nested leaves.* With $m$ leaves of share $1/m$, a single leaf of positive energy costs at least $m$ times that energy if the other leaf energies are nonnegative (`equal_share_floor` [J1](#mod-J1)). For the nested rational boxes used in the obstruction, $W_{\mathbb Q}(\mathbf 1_{[1,H]})\to1+(\gamma_{\mathrm E}-\log(4\pi))/2>0$ as $H\to\infty$: the prime contact is $\sum_{n\le H}\Lambda(n)(1/n-1/H)=\log H-\gamma_{\mathrm E}-1+o(1)$, the width–mass term is $\log H+o(1)$, and the gamma term tends to $-(\gamma_{\mathrm E}+\log(4\pi))/2$. Hence increasing the number of nested equal-share leaves can destroy the quadratic budget. This is not a positivity claim for arbitrary energies or a ban on equal shares when marked leaves are null carries or full packets.

### 3.4. Single-rate folding and its finite benchmark

Instead of forming all exterior pairs, embed both panels into one common address space. For address sets $S,T$ with coordinate projectors $P_S,P_T$ the diagonal matrix $I+P_S+(p-2)P_SP_T$ has eigenvalues $p$ on $S\cap T$, $2$ on $S\setminus T$, and $1$ elsewhere. If $h=|S\cap T|$, $m=|S|$, its determinant is $p^h2^{m-h}$ and its Gram determinant $p^{2h}4^{m-h}$. One may choose the cheaper base panel. There is one leading price, and the miss costs $\log 2$, not $\log p$ across unmatched pairs. Prime and square contacts share the directed address. The constructions `sameAddress` [F1](#mod-F1), `block_det` [F1](#mod-F1), `Layer.exact_charge` [F1](#mod-F1) and `FoldWindow.pack` [F1](#mod-F1) deliver the packed ledger; the cofinal versions `artin_of_folds` [F1](#mod-F1) and `artin_step_of_folds` [F1](#mod-F1) still require cofinal folds.

A different presentation uses two coordinate lines in $\operatorname{Sym}^1(E^2)$, with the companion a right translate (by a rotation for $S_3$). Narrow packet bands of ratio less than $7$ contain no target contact at $p\ge7$ internally. A two-input leaf-share optimization uses

$$
\frac{u}{c}+\frac{v}{1-c}-(\sqrt u+\sqrt v)^2
=\frac{((1-c)\sqrt u-c\sqrt v)^2}{c(1-c)}\qquad (u,v\ge0,\ 0<c<1).
$$

This motivates dyadic tree comparisons rather than the nested equal-share pattern. The algebraic ports include `two_line_balance` [F2](#mod-F2), `band_exclusion` [F2](#mod-F2), `dyadic_merge` [F2](#mod-F2), and `S3_step_certificate` [F2](#mod-F2). There is also a finite shear construction using a third line; the metric issue at an auxiliary probe is addressed separately in Section [4](#sec:shell).

<a name="tab:fold"></a>

**Table 2.** Audited Stage-3c normalized paid excesses on $\mathbb Q(\sqrt[3]{2},\zeta_3)$, rotation at $\gamma=1$, with sieve through $1{,}593{,}091$ ($\approx1.59$ million).

| Construction | $T=4$ | $T=5$ | $T=6$ | $T=7$ |
| --- | ---: | ---: | ---: | ---: |
| All-pairs baseline (excluding transfer) | $57.52$ | $103.63$ | $148.07$ | $212.78$ |
| Route B, folded determinant | $-4.68182$ | $-2.86728$ | $-1.43838$ | $0.24299$ |
| Route A, straight block | $-1.88340$ | $-0.84528$ | $-0.53074$ | $-0.22930$ |
| Route A, shear | $-1.42166$ | $-0.50529$ | $-0.21380$ | $0.03533$ |

All three paid prices including transfer at $T=7$ in Table [2](#tab:fold) are below the strict $S_3$ step threshold $9/32=0.28125$ and the smooth threshold $3/4$ (note that the uniform all-pairs baseline excludes transfer, unlike the paid rows). These are normalized upper costs from recorded finite-prime data, not zero ordinates or orders. The finite certificate port checks an implication for supplied inputs. For example its stated rational caps give the paid bound $-4.23+(3/5)6.73+(9/100)5=0.258<9/32$; the more precise table comes from the finite prime sieve. Neither implies the cofinal bound on its own. An earlier draft cofinal plan selected the complementary chain by the sign of a mixed energy and used an explicit filler. The next section instead cancels that energy at every finite truncation and proves a shell bound for the centered read without filler.

<a name="sec:shell"></a>

## 4. The repaired arithmetic shell bound (Stages 3d and 3f)

**Formalization status.**

The complementary replication, Minkowski short-row bound, all-scalar-block triangularization, two-test neutral substitution algebra, block normalization, determinant obstruction and quantile lemma are promoted across Stages 3d and 3f. The number-field presentation and its upstream calibrated adelic and Fontaine-jet inputs from ASHI Sections 4–7 and 8.3–8.6 remain prose; the scalar carry limit in that presentation is the promoted Stage-3e implication discussed in Section [5](#sec:carry). In particular the shell premise of the Stage 3d and 3f capstones is not constructed in Lean. Tier 1 (Section [9.3](#sec:tier1)) formalizes the route of this section, including the finite-list limits and the BV reduction, as an implication from the fixed comparison, the local rules and the explicit-formula carry to the shell bound [(1)](#eq:shell); it does not construct those hypotheses.

<a name="thm:shell"></a>

**Theorem 4.1 (Backward shells).**

Assume the filtered-jet comparison with the local rules below and the rational scalar self-energy limit of Section [5](#sec:carry). For $F\ge0$ compactly supported in $t\le T$, put $I_\ell=(T-\ell-1,T-\ell]$ and

$$
A_\ell=\max_\tau\big(\|F_\tau\|_{L^\infty(I_\ell)}+\operatorname{Var}_{I_\ell} F_\tau\big).
$$

For piecewise BV data with finite right side we have

<a name="eq:shell"></a>

$$
\tag{1}
\mathcal P(F)-R(F)\le C_L\sum_{\ell\ge0}(1+\ell)A_\ell^2 .
$$

### 4.1. Local volume, labeled contact and exact descent

Fix a totally imaginary Galois overfield $E/\mathbb Q$ of $L$. One can use $L$ itself if totally imaginary, or adjoin the splitting field of $x^4-x+1$ (positive for $x\le0$, $0<x<1$ and $x\ge1$). Put $s=[E:L]$, $e=[E:\mathbb Q]=sN$, $\delta_E=e^{-1}\log|\operatorname{disc}E|$, and $n_v=[E_v:\mathbb Q_p]/e$ for $v\mid p$. Frequency slots are $(g,x)$, $g\in\operatorname{Gal}(E/\mathbb Q)$, $x>0$. For orders $q$ put

$$
b(q)=\sum_g\int q(g,x)\frac{dx}{x},\qquad r(q)=\sum_g\int q(g,x)\frac{dx}{x^2}.
$$

Use subscript $\mathbb Q$ for the corresponding integrals without a label sum. The following local rules are the portion of ASHI used here ([2](#bib-ashi), Sections 5.1, 6.2, 6.6 and Lemma 6.18). At $v\mid p$, decompose $x=p^a y$ with $1\le y<p$. A row request of order $q(g,x)$ is the row on a common column over

$$
\mathcal S=W(\mathcal O_{\mathbb C_p^\flat})\otimes_{\mathbb Z}\mathcal O_E,
\quad\text{read modulo }\xi_{g,a}^{\,q(g,x)},\quad
(\xi_{g,a})=\ker\big(w\otimes z\mapsto\theta(\varphi^a w)g(z)\big).
$$

Here $W$ in the coefficient ring denotes Witt vectors, $\varphi$ is Witt Frobenius, $\mathbb C_p^\flat$ the tilt of $\mathbb C_p$, and $\theta$ the untilting map; evaluations use the fixed place embedding. In a scalar coordinate each successive kernel includes the product of the already imposed factors. The next pivot thus pairs the new layer with every earlier layer from distinct slots, with a pair counted once. Unordered contacts are integrated against $dy/y^2$. To see the local normalization, split the unramified coefficients using residue embeddings. In the component selected by $(g,a)$, the ASHI generator is $\pi_w-[z_{g,a}]$ for a uniformizer $\pi_w$ of $E_w$, $w=g^{-1}v$, and a Teichmüller lift with $\theta(\varphi^a[z_{g,a}])=g(\pi_w)$. It equals $1$ on the other components. Two unequal-exponent slots $(g,a-j)$ and $(g',a)$ have a contact exactly when

$$
g'g^{-1}\in\operatorname{Frob}_v^j I_v,
\qquad\text{with coefficient }p^{-a}\frac{\log p}{|I_v|},
$$

where $I_v$ is inertia. Indeed equality of components $(g^{-1}v,\mathrm{Fr}^{-a}\bar g)$, with the appropriate exponent at each slot, fixes the prime and gives the indicated *positive* power on residues. Evaluating the lower generator at the upper slot on that component compares valuations $(\log p)/|I_v|$ and $p^j(\log p)/|I_v|$; the smaller is exact, discounted by $p^{-a}$. Equal-exponent contacts are confined to distinct $g'=\sigma g$, $\sigma\in I_v$. Their coefficient after the change to $dx/x^2$ is $\nu_v(\pi-\sigma\pi)$, where $\pi$ is a local uniformizer and $\nu_v(p)=\log p$.

At an unramified place write $u_{\alpha,a}=q(\operatorname{Frob}_v^a\alpha,p^a y)$. Its unequal-exponent density is

$$
(\log p)\sum_{\alpha,a}p^{-a}u_{\alpha,a}\sum_{b<a}u_{\alpha,b}.
$$

This is one running total per common address. The sum for the first two powers uses only $u_{\alpha,a-1}+u_{\alpha,a-2}$. On a grid descending in $t$ by steps of size $\log p/m_1$, the terminal address from $(g,j)$ is $(c^{-k}g,j+km_1)$, where $c$ is Frobenius and $k=\lfloor(J_0-1-j)/m_1\rfloor$ in a grid of length $J_0$. No shared mesh for all prime logarithms is required in the volume calculation.

Let $C_v(q)$ denote the scalar contact volume and $C(q)=\sum_v n_v C_v(q)$. For $q(g,x)=f_{g|_L}(\log x)$ and $p>K$, inertia in $E$ acts trivially on $L$. For each lower label there are $s$ choices of its lift and $|I_v|$ upper partners of each such lift, canceling the inertia denominator. Weighted places above $p$ descend to the uniform Frobenius class measure: for Galois $E$, changing place conjugates the coset, and the fiber sizes over places of $L$ are constant. Powering these cosets pushes the same class measure forward. Since $p^{-a}dy/y^2=dx/x^2$ at the upper endpoint, the upper/lower height product reads

$$
\int f_\tau(t-j\log p)f_{c\tau}(t)e^{-t}\,dt
=p^{-j/2}\int F_\tau(u)F_{c\tau}(u+j\log p)\,du
$$

for $c$ the descended power label. All other contacts of nonnegative orders are nonnegative. Hence $C(q)\ge s\mathcal P(F)$. Right translation of all labels preserves $b,r,C$: it leaves $g'g^{-1}$ unchanged and transports the coefficient embeddings. (Historically, in a rank-two formulation, this motivated a right-translated rather than fiber-averaged companion.)

We specify the archimedean form used in the comparison. Write $A_\Gamma$ for the ASHI quadratic form with its gamma diagonal constant. Against $dx/x\,dy/y$ its negative unordered-pair kernels have magnitudes $1/(2|x-y|)$ for disjoint pieces of the same label and $1/(2(x+y))$ for pieces of conjugate labels, averaged over embeddings. These are the coefficients of unordered pairs in the quadratic form: its symmetric bilinear polarization has $1/4$ on each ordered pair, and the sum kernel occurs only between labels exchanged by a complex conjugation. The Lean field `arch_cross` (Section [9.3](#sec:tier1)) is an upper bound with the constant $1/2$ and the sum kernel on all pairs of labels; it is an inequality with slack, not this identity. For a constant piece of reciprocal interval $[l,h]$ and unit height, the diagonal part of $2A_\Gamma$ is

$$
-(\gamma_{\mathrm E}+\log(2\pi))(h-l)+h\log h-l\log l-(h-l)\log(h-l).
$$

Actual heights square in the diagonal, and multiply in the pair terms. The same-label diagonal and pair kernels obey subdivision, so the extension to step profiles is independent of the partition. With counting measure on labels define the energy

$$
\mathcal W(q)=A_\Gamma(q)+\tfrac12\delta_E r(q^2)+b(q)r(q)/e-C(q).
$$

It is a real quadratic form; write $\langle\cdot,\cdot\rangle_{\mathcal W}$ for its symmetric polarization. No definiteness is used.

If $D$ is common to all labels, denote the lifted profile by $\widehat D$. Let $C_p^0(D)$ be the rational contact, explicitly $\sum_{j\ge1}(\log p)\int D(x/p^j)D(x)\,dx/x^2$. At unequal exponents the partner count yields $e C_p^0(D)$ for each $v\mid p$, even if ramified. At equal exponents use the derivative of the minimal Eisenstein polynomial of $\pi$ over the maximal unramified subfield. Its valuation gives

$$
\delta_v=\nu_v(\mathfrak D_{E_v/\mathbb Q_p})
=\sum_{1\ne\sigma\in I_v}\nu_v(\pi-\sigma\pi).
$$

The ordered $(g,\sigma)$ enumeration counts each unordered pair twice, so $C_v(\widehat D)=e C_p^0(D)+(e/2)\delta_v r_{\mathbb Q}(D^2)$. Here $\sum_{v\mid p}n_v=1$ and $\sum_v n_v\delta_v=\delta_E$ by the norm of the different. Thus the second summand cancels the discriminant term exactly; the argument does not omit higher inertia. At each embedding the same-label form contributes $e$ copies of the diagonal and difference kernel. There are $e/2$ conjugate pairs, contributing $-e/4$ times the full sum-kernel integral in reciprocal coordinates. This defines the rational gamma form $A_{\mathrm{real}}$ by $A_\Gamma(\widehat D)=e A_{\mathrm{real}}(D)$, including the conjugation kernel. Both $b$ and $r$ scale by $e$. In the notation $W_E(D)=\mathcal W(\widehat D)$ we have proved

$$
W_E(D)=e W_{\mathbb Q}(D),\qquad
W_{\mathbb Q}(D)=A_{\mathrm{real}}(D)+b_{\mathbb Q}(D)r_{\mathbb Q}(D)-\sum_p C_p^0(D).
$$

The last finite-prime summation and cancellation, from the local identities as hypotheses, is `ramified_descent_exact` [E2](#mod-E2) (promoted Stage 3e). Constructing those identities as Lean number-field data is distinct from that lemma.

### 4.2. The part of ASHI comparison used here

A packet row $L_i$ is fixed in the full row space. Its order $p_i$ at a slot is the number of marked leaves there, each leaf an indicator $d_{ia}$ with a dyadic share $c_a$ common to all packets, $\sum_a c_a=1$. At every positive integer level the active packet rows are independent. At each slot one chooses an adapted list of rows with assigned orders respecting a single ordered block flag, such that at every positive level the sublist with assigned orders at least that level is a basis of the corresponding active span, with independent leading restrictions on each block. Basis changes relative to the packet rows give the product $D_{\mathrm{mult}}$ of the level determinants. *ASHI* Definitions 8.1 and 8.3 (`def:Dpresentation`, `def:Dblocks`) specify these triangularization and block-admissibility requirements, and Lemma 9.10 (`lem:E-lift`) permits lifting leading bases from the successive quotients into the active subspace. Compare Liu ([6](#bib-liu), Section 4, (4)), including the triangular and admissibility requirements. The basis changes must preserve the filtration, not just be unimodular on the unfiltered space.

With unit coordinate metrics, identity finite flags and zero weights, the *ASHI* Theorem 8.4 (`thm:D`, (8.3) `eq:Dcomparison`) comparison for rank-one scalar blocks ($\dim h=1$ for every block $h$) has baseline contribution $b(Q_h)r(Q_h)/e$ for the order $Q_h$ assigned to coordinate $h$. The packet parenthesis of *ASHI* (8.3) is $C(p_i)-b(p_i)r(p_i)/e+\sum_a\mathcal W(d_{ia})/c_a$. It equals $A_\Gamma(p_i)+\frac12\delta_E r(p_i^2)+\operatorname{Disp}(p_i)$, where $\operatorname{Disp}(p_i)=\sum_a\mathcal W(d_{ia})/c_a-\mathcal W(p_i)$. Put every discarded scalar output in its own rank-one block of order $z_j$ with leading scalar $\pm1$, and put the retained channel $q$ of each principal copy in its own rank-one block ($Q_*$ separate retained scalar blocks) also with leading scalar $\pm1$. Each discarded block has weighted finite volume $C(z_j)$; subtract this and combine its baseline into $\mathcal W(z_j)-A_\Gamma(z_j)-\frac12\delta_E r(z_j^2)$.

First apply the scalar comparison on *all* coordinates, assuming both all retained and discarded leading scalars are $\pm1$ and all level determinants satisfy $|D_{\mathrm{mult}}|=1$ at every slot (a determinant condition alone does not fix retained scalar valuations for an arbitrary presentation). Delete only the designated identically zero merge minima and identically zero complementary terminals, since their contact, baseline, squared mass, archimedean form, and energy all vanish. In the reindexed comparison [(2)](#eq:volume) below, $z_j$ ranges over exactly one residue per step per chain (including a step residue even if it happens to vanish). This deletion precedes the arbitrary-test-function reindexing of `replicated_comparison` [G1](#mod-G1); the row count $k_*$ in the norm bill $\mathcal M$ is unchanged. The resulting estimate for the weighted retained volume $\mathcal V=Q_*C(q)$ is (`equation_two` [G1](#mod-G1), `replicated_comparison` [G1](#mod-G1))

<a name="eq:volume"></a>

$$
\tag{2}
\begin{aligned}
Q_*C(q)\le{}&Q_*\frac{b(q)r(q)}{e}
+\frac{\delta_E}{2}\left(\sum_i r(p_i^2)-\sum_j r(z_j^2)\right)\\
&+\sum_i A_\Gamma(p_i)-\sum_j A_\Gamma(z_j)
+\sum_i\operatorname{Disp}(p_i)+\sum_j\mathcal W(z_j)+\mathcal M,\\
\mathcal M={}&\sum_{i:r(p_i)>0}r(p_i)\operatorname{avg}_{\sigma}
\log(\sqrt{k_*}\|L_i\|_\sigma),
\end{aligned}
$$

where every block has rank one and $k_*$ is the total number of packet rows. This is one simultaneous comparison; the archimedean terms and leaf energies are not independent budgets for each $p$. In the historical Stage-3d rank-two formulation with a right translate $q'$, both sides doubled and the baseline was $Q_*b(q+q')r(q+q')/(2e)=2Q_*b(q)r(q)/e$; after dividing by $sn^2Q_*$ (here) versus $2sn^2Q_*$ (there), the normalized equations agree identically up to the vanishing finite-amplification norm bill (`remove_companion` [G1](#mod-G1)).

### 4.3. Deterministic complementary filtration

Fix one marked interval of prime-side height $h\ge0$, on one lifted label, at $[A,Ae^\beta)$ in frequency, $A=e^{t_i}$ and $0<\beta\le1/8$. Write $S$ for its indicator and $D$ for the common carry, lifted on *all* labels, given by

$$
D_X(x)=\mathbf 1_{x<X}\left(\lfloor x/A\rfloor-\lfloor e^{-\beta}x/A\rfloor
-\lfloor(1-e^{-\beta})x/A\rfloor\right),\qquad X>2A.
$$

The carry takes values zero and one and is one on $[A,Ae^\beta)$ (Section [5](#sec:carry)). Hence $S$ and $D-S$ are disjoint indicators. Fix a height cap $H>0$ for a finite list and an integer amplification $n$. Use $Z$ leaves of share $1/Z$, where $Z$ is a power of two with $nH\le Z<2nH$ and $Z\ge2$ for $n$ large. The requested order is $w=\lfloor nh\rfloor\le Z$. Marking $a$ leaves of a packet with the same indicator $B_*$ gives dispersion $a(Z-a)\mathcal W(B_*)$, by quadraticity. Thus both full initial packets $ZS$ and $Z(D-S)$ have dispersion zero, even if $\mathcal W(D-S)$ is large.

The comparison $(x,y)\mapsto(x,y-x)$ keeps the minimum order on the diagonal, the maximum on the quotient. When both are active, lifts are $(1,1),(0,1)$ with determinant $1$ in the incoming bases. When just one is active the quotient lift is $(-1,0)$ or $(0,1)$; both have determinant of modulus $1$ in that line. At each step keep the minimum and set aside the maximum. For fixed $J$, take rounded linear descents $a_0=Z\ge\cdots\ge a_J=w$ and $b_0=Z\ge\cdots\ge b_J=0$; the latter is common to the entire list. Set $\Delta_j=a_{j-1}-a_j$, $\epsilon_j=b_{j-1}-b_j$, both at most $1+Z/J$.

$$
\begin{array}{c|c|c|c}
\text{start}&\text{fresh inputs}&\text{scalar residue at step }j&\text{final minimum}\\ \hline
ZS & a_jD & a_jD+\Delta_j S & wS\\
Z(D-S)&b_jD & b_{j-1}D-\epsilon_j S &0
\end{array}
$$

Set $H_X=\langle D,S\rangle_{\mathcal W}$. Expansion of dispersion and residue energy gives the two full costs at step $j$:

$$
\begin{aligned}
&Za_j\mathcal W(D)+2a_j\Delta_j H_X+\Delta_j^2\mathcal W(S),\\
&[b_j(Z-b_j)+b_{j-1}^2]\mathcal W(D)-2b_{j-1}\epsilon_j H_X+\epsilon_j^2\mathcal W(S).
\end{aligned}
$$

Indeed $a_j(Z-a_j)+a_j^2=Za_j$ in the first line, and the complementary mixed term comes from the previous order $b_{j-1}$ in the maximum. Telescope the order squares to obtain

$$
\begin{aligned}
P&=\sum_j a_j\Delta_j,& 2P&=Z^2-w^2-\sum_j\Delta_j^2,\\
Q_*&=\sum_j b_{j-1}\epsilon_j,& 2Q_*&=Z^2+\sum_j\epsilon_j^2 .
\end{aligned}
$$

In particular $0\le P\le Q_*$ and $Z^2/2\le Q_*\le Z^2$. Take $Q_*$ copies of the principal chain and $P$ copies of the complementary chain for that interval. At finite $X$ the mixed term vanishes by $Q_*P-PQ_*=0$. After dividing by $Q_*$, each carry coefficient is bounded by $2Z^2$ per step per chain, and each $S$ coefficient by $(1+Z/J)^2$. For the sum of all dispersions and scalar residue energies in these chains we have, per principal copy,

<a name="eq:dispersion"></a>

$$
\tag{3}
\frac{\sum\operatorname{Disp}+\sum\mathcal W(\mathrm{residue})}{Q_*}
\le 4JZ^2|\mathcal W(D)|+2J(1+Z/J)^2|\mathcal W(S)| .
$$

This comparison works for an indefinite form and does not take a limit of $H_X$. In Lean see `Descent.replication_counts` [D1](#mod-D1), `exact_mixed_cancellation` [D1](#mod-D1), `binary_packet_dispersion` [D1](#mod-D1) and `normalized_cost` [D1](#mod-D1).

### 4.4. Archimedean comparison cost

For oppositely ordered values $A_1\le B_1$ and $C_1'\ge D_1'$ at two pieces with negative pair coefficient $-\kappa_{12}$, input minus output cost is $\kappa_{12}(B_1-A_1)(C_1'-D_1')$, by expansion. Order squares are preserved. Only pairs between $S$ and $D-S$ can have opposite ordering in the chains. Their gap products are $a_j\Delta_j$ and $b_j\epsilon_j$, respectively. In particular the latter has $b_j$, not the $b_{j-1}$ in the residual energy. After dividing by $Q_*$ the multiplier of the cross-kernel magnitude $K(S,D-S)$ is at most $2Z^2$ by the descent-square identities.

Put $d_0=1-e^{-\beta}$. On the marked label, $D-S$ vanishes below $2A$. A conjugate label may contribute in the first band, whose sum-kernel cost is $O(\beta^2/A)$. For $x\in[A,Ae^\beta)$ and $y\ge2A$, either of the kernels is $O(1/y)$. Below $A/d_0$ the carry is supported on the bands $[mA,mAe^\beta)$, of $dy/y^2$-mass $d_0/(mA)$ per full band; beyond $A/d_0$ its mass is at most $d_0/A$. Thus

$$
\int_{2A}^\infty D_X(y)\frac{dy}{y^2}\le\frac{d_0}{A}
\left(1+\sum_{2\le m\le1/d_0}m^{-1}\right),\qquad
K(S,D-S)\ll A^{-1}\beta^2\log(2/\beta),
$$

uniformly in $X$. The second factor of $\beta$ comes from the $dx/x$-mass of $S$. Its gamma self term, on a single label, is $2A_\Gamma(S)=A^{-1}[-(\gamma_{\mathrm E}+\log(2\pi))d_0+\beta e^{-\beta}-d_0\log d_0]$. Together with the discriminant cost it is $O_E(A^{-1}\beta\log(2/\beta))$. The promoted `arch_pair_cost` [D1](#mod-D1) and `comparison_preserves_squares` [D1](#mod-D1) give the comparison algebra; the kernel estimates are the prose application.

### 4.5. All-scalar-block presentation and collapse of ASHI Section 8 (Stage 3f; Repair #1)

Assuming the finite interval list is nonempty (the empty list is vacuous), lift each label to $E$ to obtain $M\ge1$ lifted intervals, fix a positive integer $J\ge1$ and a sufficiently large positive integer $n$ so that $Z\ge2$, and form the rounded order $q=\sum_{i=1}^M w_i S_i$ with $w_i=\lfloor nh_i\rfloor$. Rather than forming a companion right translate $q'$ and a rank-two block $\operatorname{Sym}^1(E^2)$, we place the retained channel $q$ of each principal copy on its own *rank-one scalar block* ($Q_*$ separate retained scalar blocks, not one global block for all copies) and place every discarded residue $z_j,z'_j$, merge zero-minimum, and complementary terminal on its own rank-one scalar block (dropping the identically zero merge minima and complementary terminals after applying the comparison, as explained in Section 4.2).

Explicitly, in each principal copy with $M$ lifted chains of depth $J$ and input row coefficients $v_{ij}$ ($0\le j\le J$), define scalar coordinates $u_i=v_{i0}$, $z_{ij}=v_{ij}-v_{i0}$ ($1\le j\le J$), $c_1=u_1$, $c_i=u_i-c_{i-1}$, and $m_i=c_{i-1}$ ($2\le i\le M$), ordered as $(m_2,\ldots,m_M,c_M,z_{1J},\ldots,z_{11},\ldots,z_{MJ},\ldots,z_{M1})$ with retained block $c_M$; each complementary copy uses $(u,z'_J,\ldots,z'_1)$ with $u=v_0$, $z'_j=v_j-v_0$. The resulting global packet matrix $L$ is square integral of dimension $k_*=r=(J+1)(MQ_*+\sum_i P_i)$ with $\det L=\pm1$, so every active subset of rows is independent over $E$. At each slot choose one adapted list of rows with assigned orders so that at every positive level the sublist with orders at least that level is a basis of the corresponding active span: on a marked chain put $U_t=\sum_{a=0}^t L_{ia}$, use $-U_{j-1}$ for residue $j$ with the previous order, and use $(-1)^{M-i}U_J$ for a positive principal terminal; off the mark use the original positive fresh rows (and the complementary terminal is zero). Before signs and permutations each active change is unitriangular; after them every retained and discarded pivot is $+1$ and the determinant has absolute value $1$, with all coordinates having the indicated prefix order, without invoking `lem:E-lift`.

The square presentation just given is proved in prose (and in `paper/stage3f_collapsed_thm84.tex` / `.md`). Lean proves a parallel padded slot presentation (`Chains.presentation` [G1](#mod-G1), `Chains.signed_pivots` [G1](#mod-G1)) with the same nonzero order profiles; its initial row has Euclidean norm $\sqrt{J+2}$, which would also suffice in the norm bill. For paper step $t=1,\ldots,J$, the Lean indexing uses residue index $j=t-1$, fresh row index $j+1=t$, and `.drop j`; `Chains.residue_profiles` [G1](#mod-G1) yields $a_t D+(a_{t-1}-a_t)S$ and, instantiated separately with the complementary descent, $b_{t-1}D-(b_{t-1}-b_t)S$, while positive paper level $l$ corresponds to Lean $l-1<\text{order}$. Disjointness of positive terminals within a copy (`Chains.Separated` [G1](#mod-G1)) guarantees at most one active leading row on the retained coordinate, giving exact prefix ranks `ScalarSlot.dprefix` [G1](#mod-G1), mass conservation `dmass` [G1](#mod-G1), and retained order $q$ per principal copy (`Chains.retained` [G1](#mod-G1)).

Because every output block has rank one ($r_h=1$) and zero finite flag weights ($w_v=0$, $F_{vh}=(1)$, $S_v=0$, target $G_h=0$), the following higher-rank steps are unnecessary in the optional reconstruction sketch in `paper/stage3f_collapsed_thm84.tex` (and `.md`):

1. *No symmetric-power stability.* *ASHI* Definition 8.3 (`def:Dblocks`) admits every scalar block unconditionally; $\operatorname{Sym}^N(E^2)$ and the half-mass inequality $M(V)\le\frac12(W+r(a)/e)$ never enter.
1. *Minkowski's first theorem on every high band.* With $s$ denoting a band scale (not $[E:L]$), $\rho=e^\delta$, and $\mathrm{res}$ meaning the scaled band $[s/p,\rho s/p]$ lies in a single common partition piece, put $q_v=Q_h(\phi_v^{-1}\sigma,s/p)$, $A_s=\sum_{p\ \mathrm{res}}\log p\sum_{v\mid p}n_v q_v$, and $\Delta_h=r(Q_h)/e$. For a scalar block $h$ and $\sigma\in\operatorname{Gal}(E/\mathbb Q)$, the auxiliary lattice $\Lambda_{h,\sigma}(s)$ is the single fractional ideal $I_{h,\sigma}(s)=\prod_{p\ \mathrm{res}}\prod_{v\mid p}\mathfrak p_v^{-q_v}$ containing $\mathcal O_E$, of norm $\log\mathrm N(I)=-eA_s$. Fixing first the field and finite presentation, then $\eta>0$, then sufficiently small $\delta>0$, and then sufficiently large band scales $s$, Minkowski's first theorem (`scalar_minkowski` [G2](#mod-G2)) yields a nonzero short row $\chi\in I_{h,\sigma}(s)$ with $\log\|\chi\|_\infty\le -A_s+O_E(1)\le s(-\Delta_h+\eta)$ on *every* sufficiently high band (`every_high_band` [G2](#mod-G2)), bypassing rank-two successive minima, projective height counting, bad-run bounds, and `rem:Dhalf` in *ASHI* Section 8.2.
1. *Consecutive split-prime covering and two-test substitution.* Since every high band works without gaps, for every sufficiently large completely split prime $P$ taking $\lceil\log P/\delta\rceil$ consecutive bands above $P$ covers $\mathbb R/(\log P)\mathbb Z$ (`consecutive_cover` [G2](#mod-G2)), removing the bounded-gap exceptional-prime variance argument. Moreover $T^v=T^0$ identically (`zero_flag` [G2](#mod-G2)), leaving only two reference tests $T^0,T^-$ with tile squeeze $b_y\le\omega_0 te\log(1+2M_y/P)=O(P^{-1})$, where $t$ is the tap top, $\omega_0$ the sector mass, and $M_y$ the fixed output digit bound (`tile_squeeze` [G2](#mod-G2), `neutral_two_tests` [G2](#mod-G2), `all_scalar_volume_comparison` [G2](#mod-G2)).

Historically, if one instead retained the Stage-3d rank-two block $\operatorname{Sym}^1(E^2)$ on $(q,q')$, stability held at equality on $Ee_1,Ee_2$ ($W=0$, $r(q)=r(q')$) as permitted by `lem:Drows` and `rem:Dhalf`, still requiring no auxiliary probes.

**Remark 4.2 (Repair #1: why a metric shortcut in an earlier draft fails).**

In an earlier, unpublished draft of this project we attempted an auxiliary three-probe argument justified by Hermitian volume preservation on a five-to-two quotient

$$
(x_1,x_2,x_3,x_4,x_5)\longmapsto (x_1+x_3+x_5,\ x_2+x_4+x_5).
$$

That shortcut fails: the $e_1+e_2$ probe has a unit input line but image length $\sqrt2$, with no active kernel at this level. *ASHI* `E4:det` is the determinant map from the product of *output* determinant lines back to the input. Its norm ratio is therefore $1/\sqrt2$, not $1$. Full-space integral unimodularity does not correct that ratio. If probes are kept, one must use `lem:E-lift` with the actual leading row $e_1+e_2$ and its raw active preimage, the fifth coordinate. The fixed integral section through the first two coordinates is not active at that slot. The determinant in the active input basis is $1$, just as for the two main coordinates and the first two probes. Thus $|D_{\mathrm{mult}}|=1$; the leading log norm $\frac12\log 2$ belongs to the probe, not to the level determinant integral. Equal extra masses $r_0$ on the three probe directions preserve the half-mass inequality: the two main directions have $m+r_0$, the third $r_0$, and the total is $2m+3r_0$. Order-one probes on a fixed spare interval would have at most $O_{\mathrm{list}}(n)$ extra cost per principal copy, negligible after dividing by $2sn^2$. Both the probe-free rank-two repair and the Stage-3f all-scalar-block presentation omit all probes and incur no such cost. The promoted distinction is `probe_metric_obstruction` [D1](#mod-D1) versus `probe_raw_active_lift` [D1](#mod-D1).

### 4.6. Normalization and absence of cutoff leakage

The difference of squared orders in [(2)](#eq:volume) is the sum of the squares of the individual final orders, because the filtration preserves their multiset at every slot. Telescope the archimedean terms along each chain *before* merging disjoint final intervals (`arch_telescope` [G1](#mod-G1)). The difference is the sum of their individual $w_i^2 A_\Gamma(S_i)$ plus the comparison costs. In particular the full starting $Z(D-S)$ is accounted for in this telescope. There is no subtraction of $A_\Gamma$ of the merged block in [(2)](#eq:volume), and no claim that merging itself saves archimedean cost.

Independently replicated retained scalar blocks contribute $Q_*$ times $b(q)r(q)/e$, not the baseline of the sum of their orders in one global block (which would cost $Q_*^2$). The normalizing divisor is $sn^2Q_*$ (`scalar_rate` [G1](#mod-G1), `scalar_rate_limit` [G1](#mod-G1)). As $n\to\infty$, $b(q)/n\to sM_0(F)$ and $r(q)/n\to sM_-(F)$. Since $e=sN$, the normalized baseline tends to $R(F)$ and the normalized volume dominates $\mathcal P(F)$ in the rounding limit. The finite reads of $q$ involve only finitely many prime powers on its *fixed* support; continuity of the quadratic reads in the interval heights justifies rounding.

For fixed list and $J$ the number of input rows is $k_*=(J+1)(MQ_*+\sum_i P_i)=O_{\mathrm{list},J}(Q_*)$, not $Z$ times this number: leaves are not rows. Each row has Euclidean norm at most $\sqrt{M+J}$ and $r$-mass $O_{\mathrm{list}}(Z)$ since $r(D)\le e/A$ and $0\le S\le D$. Thus (`norm_bill_limit` [G1](#mod-G1))

$$
\frac{\mathcal M}{sn^2Q_*}=O_{\mathrm{list},J}\!\left(\frac{1+\log n}{n}\right)\longrightarrow0 .
$$

(For the doubled rank-two twin matrix, $\mathcal M_{\mathrm{twin}}=2\mathcal M+(\log 2)\sum_i r(p_i)$, giving an identical vanishing limit.) Although $b(D)=\frac e2\log(X/A)+O_{E,A,\beta}(1)$, it never occurs alone in the residual bill. This size follows by writing the carry as the signed sum of three fractional parts, each with mean $1/2$ and bounded primitive after centering, and integrating against $dx/x$. Every term involving this growing width was absorbed into $\mathcal W$ in [(2)](#eq:volume) at finite $X$. The mixed energy cancels before the limit, and the remaining $\mathcal W(D)=eW_{\mathbb Q}(D_X)$ tends to zero. No $\log X$ term is charged to the final price.

Take $X\to\infty$ for fixed list, $n,J$, then $n\to\infty$ for fixed $J$, finally $J\to\infty$. Equivalently, for one tolerance choose the list, then $J,n,X$ in that order. The $\mathcal W(S)$ term of [(3)](#eq:dispersion), after normalization, has limiting cost $O_{\mathrm{list}}(H^2/J)$. Including the gamma and discriminant self terms and the cross-kernel estimate now gives (`equation_four` [G1](#mod-G1))

<a name="eq:list"></a>

$$
\tag{4}
\mathcal P(F)-R(F)\le C_E\sum_i e^{-t_i}
\big(h_i^2\beta_i+H^2\beta_i^2\big)\log(2/\beta_i)
$$

for any finite list of disjoint intervals within each label with $0<\beta_i\le1/8$. More precisely the same majorant, up to any prescribed tolerance, bounds the normalized retained price minus the baseline. The promoted `scalar_rate` [G1](#mod-G1), `scalar_rate_limit` [G1](#mod-G1), and `promoted_shell` [G1](#mod-G1) check the separate-block scalar divisor ($sn^2Q_*$) and wire a shell-quadrature assumption to `StageShellInput` [D2](#mod-D2) (for the historical rank-two divisor $2sn^2Q_*$, see `independent_block_normalization` [D1](#mod-D1)). No uniformity of $J,n,X$ in a growing window is needed.

### 4.7. BV reduction by one random interval per cell

On a bounded cell let $h\ge0$ be BV, extended by zero, with a right-continuous representative. Its distributional derivative is $\mu_+-\mu_-$ with both masses $m=\operatorname{Var}_{\mathbb R}(h)/2\le\sup h+\operatorname{Var}_{\mathrm{cell}}(h)/2$. For $m>0$ let $Y_+,Y_-$ be the lower quantiles of $\mu_+/m,\mu_-/m$ at one Lebesgue-uniform $U_0\in(0,1)$. The two distribution functions differ by $h(t)/m\ge0$. By right continuity, $Y_\pm\le t$ is equivalent, up to null endpoints, to $U_0\le\mu_\pm(({-\infty},t])/m$. This proves $Y_+\le Y_-$ and

$$
\Pr(Y_+\le t<Y_-)=h(t)/m .
$$

Thus the expected profile $m\mathbf 1_{[Y_+,Y_-)}$ is $h$, with one interval, even if $h$ has many oscillations. Use the zero profile when $m=0$. See `common_uniform_interval` [D1](#mod-D1) for the Lebesgue statement with the right-gap conditions on the cumulative functions.

Divide each $I_\ell$ into $\lceil16e^{2\ell}\rceil$ cells of length $\rho_\ell$. Use independent choices on the labeled cells for $f_\tau=e^{t/2}F_\tau$. By the product rule for variation, the possible heights on shell $\ell$ are at most $C e^{(T-\ell)/2} A_\ell$. Take the common cap $H=C e^{T/2}\max_\ell A_\ell$ (the zero profile needs no estimate). Both $b\log(2/b)$ and $b^2\log(2/b)$ increase for $0<b\le1/8$. In [(4)](#eq:list) the self terms per shell therefore cost $O_L((1+\ell)A_\ell^2)$; the common-cap terms cost $O_L((1+\ell)e^{-\ell}(\max A_\ell)^2)$, since $e^\ell\rho_\ell\ll e^{-\ell}$. The latter sum is also bounded by the right side of [(1)](#eq:shell).

Every delay is at least $\log 2>\rho_\ell$, so its two arguments use distinct cells. Independence across these cells preserves the expected *uncentered* correlation exactly, including squares. In $R$ only an identical labeled cell can give covariance. The envelope and reciprocal mass cutoffs bound the two-moment product there by $O(A_\ell^2\rho_\ell^2/N)$; summing gives an error $O(\sum_\ell A_\ell^2\rho_\ell)$. Taking expectations in [(4)](#eq:list) proves [(1)](#eq:shell). For a single finite volume presentation at a tolerance, approximate the joint expectation of $(\mathcal P,R)$ by a point in the convex hull of finitely many outcomes; by Carathéodory in $\mathbb R^2$ at most three suffice. Scale each outcome by the square root of its weight and take a direct sum with common $J,n,X,Z,Q_*$. Baseline and correlations are quadratic, and the common-cap cost remains bounded, with at most three contributions. This preserves the two large terms simultaneously, rather than approximating one exponentially large term by a small relative error. This completes the proof of Theorem [4.1](#thm:shell).

<a name="sec:carry"></a>

## 5. Unshifted rational Nyman–Beurling carry (Stage 3e)

**Formalization status.**

The binary carry, Mellin continuation, Gram sampling and dyadic contraction are in the promoted Stage-3e modules; their statements do not assume RH or positivity of $W_{\mathbb Q}$. The identification of the arithmetic energy with the grouped explicit formula and the construction of the zero buckets are classical inputs at the Lean boundary. The derivation here uses neither the mixed-null estimate nor the rate in *ASHI* Lemma 9.6. In Tier 1 this input is the single hypothesis `FullCarry` [T2](#mod-T2), which fixes the gamma form and requires the pairing $w=1-\bar z$ and the true multiplicities of the zeros (Sections [9.3](#sec:tier1) and [9.4](#sec:status)).

### 5.1. Band structure and Mellin transform

Here *rational* refers to the base field $\mathbb Q$, not the slopes. For real $U,V>0$ define

$$
\begin{aligned}
D_\infty(U,V,x)&=\lfloor(U+V)x\rfloor-\lfloor Ux\rfloor-\lfloor Vx\rfloor,\\
D_X(U,V,X,x)&=\mathbf 1_{x<X}D_\infty(U,V,x)\qquad (x>0).
\end{aligned}
$$

These are `D_inf` [E2](#mod-E2) and `D_X` [E2](#mod-E2). The carry is binary by the addition rule for floors and vanishes for $x<1/(U+V)$. For $x<1/V$, it is one exactly if $Ux<m\le(U+V)x$ for an integer $m\ge1$. With $U=e^{-\beta}/A$, $V=(1-e^{-\beta})/A$ the support below $1/V$ is exactly the union of $[mA,mAe^\beta)$ cut at $1/V$. The first band is included in full when $\beta\le1/8$; this proves $S\le D$ for the choice of $X$ above. Counting the full masses from $2A$ to $1/V$ and using the crude tail past $1/V$ gives the band bound in Section [4](#sec:shell), formalized by `interval_le_carry` [E2](#mod-E2) and `carry_band_tail` [E2](#mod-E2).

For $H(D,s)=\int_0^\infty D(x)x^{-s-1}\,dx$ and $\operatorname{Re}s>1$, integrate $\lfloor ax\rfloor=\sum_{m\ge1}\mathbf 1_{[m/a,\infty)}(x)$ term by term. The absolute integral sum is dominated by $\sum_m(m/a)^{-\operatorname{Re}s}/\operatorname{Re}s$. Hence

$$
H(D_\infty,s)=\big((U+V)^s-U^s-V^s\big)\zeta_{\mathbb Q}(s)/s .
$$

Let $c(s)=(U+V)^s-U^s-V^s$. It is entire and $c(1)=0$. The integral for $D_\infty$ is holomorphic on $\operatorname{Re}s>0$ by local dominated differentiation (on closed substrips the extra powers of $\log x$ are integrable). With $\zeta_1(s)=(s-1)\zeta_{\mathbb Q}(s)$ extended at $1$, the identity continues as

$$
sH(D_\infty,s)=\frac{c(s)-c(1)}{s-1}\,\zeta_1(s),
$$

where the divided difference takes $c'(1)$ at $1$. This is not a product of zero with a finite assigned value of $\zeta_{\mathbb Q}(1)$. In particular $H(D_\infty,\rho)=0$ at each nontrivial zeta zero. See `carry_mellin_eq_zeta` [E2](#mod-E2), `carry_continuation` [E2](#mod-E2) and `carry_vanishes` [E2](#mod-E2).

### 5.2. Dyadic bounds and sampling from zero counts

Write $T_X(s)=\int_X^\infty D_\infty(x)x^{-s-1}\,dx$ and $I_X(s)=T_X(s)-T_{2X}(s)$. Then $|T_X(s)|\le X^{-\sigma}/\sigma$ for $\sigma=\operatorname{Re}s>0$, and $H(D_X,\rho)=-T_X(\rho)$. On $(X,2X]$ each floor $\lfloor ax\rfloor$ is a sum of at most $2aX$ jump indicators; the integral for each is bounded by $2X^{-\sigma}/|s|$ from its two endpoints. Adding over slopes $U+V,U,V$ gives the all-height bound

$$
|I_X(s)|\le\frac{8(U+V)X^{1-\sigma}}{|s|},
$$

with no restriction on the ordinate. These are `truncation_tail` [E2](#mod-E2), `dyadic_block_bound` [E2](#mod-E2) and `dyadic_high_bound` [E2](#mod-E2).

For a finite list of points $s_j$ with positive real parts $\sigma_j$, put $B_X(s_j)=X^{\sigma_j}|I_X(s_j)|$. On $(X,2X]$ the functions $v_j(x)=X^{\sigma_j}x^{-s_j-1}$ have Gram entry bounded by

$$
\left|\int_X^{2X}v_j(x)\overline{v_i(x)}\,dx\right|
\le \frac{2}{X|s_j+\bar s_i+1|}.
$$

This follows by direct integration. If every row sum of $2/|s_j+\bar s_i+1|$ is at most $K_b^2$, then for any coefficients $a_j$ the squared norm of $\sum_j\bar a_j v_j$ is at most $(K_b^2/X)\sum_j|a_j|^2$, by $2|a_i a_j|\le|a_i|^2+|a_j|^2$. Take $a_j=\int_X^{2X}D_\infty v_j\,dx$. Pairing the combination with $D_\infty$ yields $\sum |a_j|^2$, bounded by $\|D_\infty\|_2\|\sum\bar a_j v_j\|_2$. Using $\|D_\infty\|_2^2\le X$ and dividing, unless the sum is zero, gives $\sum_j B_X(s_j)^2\le K_b^2$. This is `sampling_from_count` [E2](#mod-E2); a sampling or mean-value theorem is not an extra hypothesis.

### 5.3. The explicit-formula input and the contraction

The classical rational explicit formula in the normalization above is

$$
W_{\mathbb Q}(D_X)=\tfrac12\operatorname{Re}\sum_\rho
H(D_X,\rho)\overline{H(D_X,1-\bar\rho)}
$$

with multiplicities. For the normalization, the Mellin test $H(D_X,s)\overline{H(D_X,1-\bar s)}$ is the Mellin transform, in the delay ratio $y$, of $\int D_X(x/y)D_X(x)\,dx/x^2$. The Euler terms in the right-line integral give $-\sum_p C_p^0(D_X)$. The $\Gamma_{\mathbb R}$ term gives $A_{\mathrm{real}}$ by the two kernels of Section [4](#sec:shell); the digamma computation is given in Section [7](#sec:poles). Shifting the completed logarithmic derivative, reflection halves the divisor sum, and the simple poles at $0,1$ give $-b_{\mathbb Q}(D_X)r_{\mathbb Q}(D_X)$ on that side. This identifies the formula without any location assumption on $\rho$. For fixed $X$ both Mellin factors decay as $O_X((1+|\operatorname{Im}s|)^{-1})$ on the contour strip, so the grouped sum agrees with the absolutely convergent explicit formula using the classical zero count. In Lean the displayed grouped identity is a hypothesis, not the conclusion of the sampling lemma.

Pair each zero $\rho$ with $\rho^\dagger=1-\bar\rho$ by the functional equation, retaining multiplicities in each list. Bucket them at sizes $16^k$, for example $16^k\le |\operatorname{Im}\rho|<16^{k+1}$ for $k\ge1$, with smaller ordinates in bucket zero. For a sufficiently large constant $C$ depending on $U,V$, set $K_b=C(k+1)\ge1$. The classical inputs to `Sample` [E2](#mod-E2) in each bucket are:

- Riemann–von Mangoldt and the unit-interval count give length at most $K_b^2 16^k$ with multiplicities. The height bound is $K_b|s_j|\ge8(U+V)16^k$; enlarge $C$ for the finite bottom bucket.
- The de la Vallée Poussin zero-free region at $1$, reflected at $0$, gives $\sigma_j\gg (k+1)^{-1}$ on both lists. This implies $K_b 2^{-\sigma_j}\le K_b-1$ after increasing $C$. It requires no lower bound $\sigma_j\ge1/2$.
- The number of ordinates in any unit interval in the bucket is $O(k+1)$. The real part of $s_j+\bar s_i+1$ is at least $1$ and its imaginary part is an ordinate difference. Summing in unit distance intervals bounds each reciprocal row sum by $O((k+1)\sum_{m\ll16^{k+1}}(1+m)^{-1})=O((k+1)^2)$, also for repeated zeros. This proves the needed row bound from the count.

For $X\ge1$ define $S_X(s)=X^{\operatorname{Re}s}|T_X(s)|$. Splitting off a block gives $S_X\le B_X+2^{-\sigma}S_{2X}$. Weighted Cauchy–Schwarz with the gap gives $K_b S_X^2\le K_b^2 B_X^2+(K_b-1)S_{2X}^2$. Sum in a bucket, use the Gram bound, and take the supremum for $X\ge1$; it is finite by $S_X\le1/\sigma$. This yields $\sum S_X^2\le K_b^4$. Also $\sum B_X^2\le K_b^4 X/4^k$: for $X\ge4^k$ use sampling, and for $1\le X\le4^k$ use $B_X\le K_b X/16^k$ and the bucket length. These are `Sample.tail_sq` [E2](#mod-E2) and `Sample.block_sq` [E2](#mod-E2).

Let $P_X=\sum S_X(s_j)S_X(s_j^\dagger)$ in a bucket. In the product of the tail splittings the two errors can be bounded above by $B_X S_X^\dagger+B_X^\dagger S_X$: if either factor is below its block bound this is immediate; otherwise multiply the two nonnegative differences. The remaining term is at most $P_{2X}/2$ since the two real parts sum to one. Bound the errors by Cauchy–Schwarz to get

$$
P_X\le 2K_b^4\sqrt X/2^k+P_{2X}/2,
\qquad P_X/\sqrt X\le 8K_b^4/2^k.
$$

The second inequality is the supremum contraction for $P_X/\sqrt X$, bounded by $K_b^4$ before contracting since $X\ge1$; its delayed coefficient is $1/\sqrt2\le3/4$. The bucketed product of Mellin transforms is bounded in absolute value by $P_X/X$ (use the negative tails). Hence $8K_b^4/2^k$ is a summable majorant over buckets. Every fixed bucket tends to zero by the pointwise tail bound. Dominated convergence proves $W_{\mathbb Q}(D_X)\to0$. The exact formal implications are `pair_estimate` [E2](#mod-E2), `bucket_bound` [E2](#mod-E2) and `carry_self_energy_tendsto_zero` [E2](#mod-E2). This proof does not substitute a sum of squares for an off-line paired product. Exact descent then gives the limit of $W_E(D_X)$ in [(3)](#eq:dispersion) without an energy-sign hypothesis.

**A variant without the zero-free region.**

The limit $W_{\mathbb Q}(D_X)\to0$ also follows from the explicit formula, the functional equation, the count of zeros in unit intervals of ordinates and the vanishing $H(D_\infty,\rho)=0$ alone, without the zero-free region and without the contraction. Put $a=1/(U+V)$ and $L=1+\log X$, let $X\ge\max(3,2a)$, and let the implied constants depend on $U$ and $V$. The claim is

$$
\sum_\rho\big|H(D_X,\rho)\,H(D_X,1-\rho)\big|\ll\frac{L^4}{X},
$$

which with the explicit formula gives $|W_{\mathbb Q}(D_X)|\ll L^4/X$. Let $Z$ be the multiset of zeros with $|\operatorname{Im}\rho|\le X^3$, write $\sigma=\operatorname{Re}\rho$, and for $Y>0$ let $B_Y(\rho)=Y^{\sigma}\big|\int_Y^{2Y}D_\infty(x)x^{-\rho-1}\,dx\big|$. A unit interval of ordinates of height at most $X^3$ contains $O(L)$ zeros with multiplicity, so every row sum of $2/|\rho+\bar\rho'+1|$ over $Z$ is $O(L^2)$, and the sampling bound of Section 5.2 gives $\sum_{\rho\in Z}B_Y(\rho)^2\ll L^2$, uniformly in $Y$. For the zeros of $Z$ with $\sigma<1/L$ split $(0,X]$ into the blocks $(Y,2Y]$ with $Y=2^{-j-1}X$, $j\ge0$. Only the $O(L)$ blocks with $2Y>a$ meet the support of $D_\infty$, and for these $(X/Y)^{\sigma}\le(2X/a)^{1/L}\ll1$; the triangle inequality in $\ell^2$ therefore bounds the $\ell^2$ norm of $X^{\sigma}|H(D_X,\rho)|$ over these zeros by $O(L^2)$. For the zeros of $Z$ with $\sigma\ge1/L$ use $H(D_X,\rho)=-T_X(\rho)$ and the blocks $(Y,2Y]$ with $Y=2^jX$, $j\ge0$, on which $(X/Y)^{\sigma}\le2^{-j/L}$; the same inequality gives the bound $O(L)\sum_{j\ge0}2^{-j/L}=O(L^2)$. Hence $n(\rho)=X^{\sigma}|H(D_X,\rho)|$ has $\ell^2$ norm $O(L^2)$ on $Z$. The reflection $\rho\mapsto1-\rho$ permutes $Z$ with multiplicities, and $|H(D_X,\rho)H(D_X,1-\rho)|=n(\rho)\,n(1-\rho)/X$, so that by the Cauchy–Schwarz inequality the zeros of $Z$ contribute $O(L^4/X)$. For the remaining zeros, $D_X$ is the indicator function of a union of $O(X)$ intervals contained in $[a,X)$, and each interval contributes at most $2\max(1,a^{-1})/|\rho|$ to $H(D_X,\rho)$, uniformly for $0<\sigma<1$; so $|H(D_X,\rho)H(D_X,1-\rho)|\ll X^2/|\operatorname{Im}\rho|^2$, and by the count of zeros these terms contribute $O\big(X^2\sum_{n\ge X^3-1}\log(3+n)/n^2\big)=O(L/X)$. No location of the zeros is used: the reflection only rearranges the sum. The Lean statements are those of the first derivation: `FullCarry` [T2](#mod-T2) asks for buckets with all the bounds of `Sample` [E2](#mod-E2), among them the gap, and `carry_self_energy_tendsto_zero` [E2](#mod-E2) uses the contraction. The variant is not formalized, and *ASHI* Lemma 9.6 gives a stronger rate. It was proposed in a review of a draft of this paper that was made with an AI system; an AI system used for this project checked the argument.

<a name="tab:carry"></a>

**Table 3.** Finite scalar carry diagnostics for $A=1$, $\beta=0.1$; the five-pair subtotal is not the full energy.

| $X$ | $\lvert H(D_X,\rho_1)\rvert$ | First five conjugate pairs | Full $W_{\mathbb Q}(D_X)$ |
| ---: | ---: | ---: | ---: |
| $100$ | $0.00360414$ | $2.99524769\times10^{-5}$ | $0.005363127175$ |
| $1000$ | $0.00111819$ | $2.71874875\times10^{-6}$ | $0.0008208328684$ |
| $10000$ | $0.000353534$ | $2.71529084\times10^{-7}$ | $0.0001108724006$ |

<a name="sec:location"></a>

## 6. Critical-line location by rational Landau–Laplace continuation

**Formalization status.**

The measure-theoretic Landau implication, multiplier, continuation and reflection implications are promoted Stage 3e. The local prime-power mass identities are promoted Stage 3d. Applying them to Artin Euler factors, meromorphic continuations and functional equations uses the classical inputs; the arithmetic majorant comes from the prose shell theorem. Tier 1 formalizes this location argument for the Artin Euler products of Stage 3g, given the shell bound and the classical record `ClassicalArtinData` [H3](#mod-H3) (Section [9.3](#sec:tier1)).

### 6.1. Two short windows and a nonnegative Laplace transform

Compare the two-window rational/Laplace location argument in ([6](#bib-liu), Section 6). Fix $0<\beta<1/8$, $b_0(t)=e^{-t/2}\mathbf 1_{[0,\beta)}(t)$, and let $H_\beta(v)=\int b_0(t)b_0(t+v)\,dt$. It is even and supported in $[-\beta,\beta]$. Its bilateral Laplace transform is

$$
W(z)=\int H_\beta(v)e^{-zv}\,dv
=\prod_{\pm}\frac{1-e^{-(1/2\pm z)\beta}}{1/2\pm z}.
$$

Each apparent denominator zero is removable. For $|\operatorname{Re}z|<1/2$ each numerator is nonzero because the exponential has modulus less than one. Put $B_0=W(1/2)=\beta(1-e^{-\beta})$. On the imaginary axis the factors are conjugates and $W(i\gamma)>0$, including $\gamma=0$. This is pointwise, not a uniform lower bound as $|\gamma|\to\infty$. The four statements correspond to `W_entire` [E1](#mod-E1), `W_ne_zero_strip` [E1](#mod-E1), `W_imag_pos` [E1](#mod-E1) and `W_half` [E1](#mod-E1).

For $x\ge0$ and a group element $c$ define

$$
\begin{aligned}
q_c(x)&=\sum_{p>K,\ j\ge1}\frac{\log p}{p^{j/2}}a_{p,j}(c)H_\beta(x-j\log p)
-\frac{B_0}{N}e^{x/2},\\
J_c(x)&=q_c(x)-\frac{B_0}{N}e^{-x/2}.
\end{aligned}
$$

These functions are central in the label and locally bounded. For $x>\beta$ place a bump $b_0$ on label $1_G$ at zero and one on label $c$ at $x$. Only earlier-to-later transport contributes since all positive prime delays exceed $\beta$; this remains true for $c=1_G$. The trivial term is $(B_0/N)(2+e^{x/2}+e^{-x/2})$, from the two exponential moments, so the centered correlation is $J_c(x)-2B_0/N$. The later bump costs boundedly in the shell inequality and the earlier is at distance $x+O(1)$ with bounded sup and variation. Consequently $q_c(x)\le C(1+x)$ after absorbing the compact range. Define $U(x)=\sum_c(C(1+x)-q_c(x))\ge0$ on the positive ray.

Write $D_\chi(s)=-L'(s,\chi)/L(s,\chi)$, and $D_{\chi,K}$ for its omitted Euler terms at $p\le K$. The latter is holomorphic for $\operatorname{Re}s>0$, since the inertia-invariant Frobenius eigenvalues have modulus one. For $\operatorname{Re}s>1$ the prime-power coefficients are traces. The identity $\sum_c a_{p,j}(c)\chi(c)=\chi(\operatorname{Frob}_p^j)$ holds by centrality of $\chi$. Crucially, $\sum_c a_{p,j}(c)=1$: these are probabilities on the powers of a *single* Frobenius class. Thus $D_{\mathbf 1}(s)=-\zeta_{\mathbb Q}'(s)/\zeta_{\mathbb Q}(s)$, the logarithmic derivative of the *rational* trivial factor (denoted $D_1$ in the source), not that of the regular representation or of $\zeta_L$. These pushforward identities are `powerMass_trivial` [D2](#mod-D2) and `powerMass_character` [D2](#mod-D2).

With $s=1/2+z$ and $\mathcal L$ the positive-ray Laplace transform, for $\operatorname{Re}z>1/2$ absolute convergence and the support of $H_\beta$ give

$$
\mathcal L U(z)=NC(z^{-1}+z^{-2})
-W(z)(D_{\mathbf 1}(s)-D_{\mathbf 1,K}(s))+B_0/(z-1/2).
$$

There is no endpoint correction to the translate integral since $j\log p>\beta$. At $z=1/2$ the simple pole of $D_{\mathbf 1}(s)$ has residue $+1$ and cancels by $W(1/2)=B_0$. More explicitly, the regular expression uses $W(z)\zeta_1'(s)/\zeta_1(s)$ minus the divided difference of $W$ at $1/2$, together with the elementary and omitted-factor terms. For $0<s<1$ real, the ordered alternating sum $\eta(s)=\sum_{n\ge1}(-1)^{n-1}n^{-s}$ is positive, since the even partial sums are sums of strictly positive pairs. The identity $\eta(s)=(1-2^{1-s})\zeta_{\mathbb Q}(s)$ extends from $s>1$ by analytic continuation in $\operatorname{Re}s>0$. Thus there is no real zero in $(0,1)$, and the Euler product covers $s>1$. In particular the continued expression is regular near the entire positive real $z$-axis. This is the application of `zeta_ne_zero_real_unit_interval` [E2](#mod-E2), `eta_pos_unit_interval` [E2](#mod-E2) and `landau_rational` [E2](#mod-E2). A possible Dedekind Landau–Siegel zero does not enter this argument.

**Lemma 6.1 (Landau for a nonnegative Laplace transform).**

Let $U$ be nonnegative measurable on the positive ray, with a convergent Laplace integral at one positive parameter. If its germ to the right continues analytically along the positive real axis, then $\int_0^\infty e^{-t x}U(x)\,dx<\infty$ for every $t>0$.

*Proof.*

Use the measure $U(x)\,dx$ and let $a$ be the infimum of the positive convergence parameters. If $a>0$, take $h>0$ small, $h<a$, so a regular disk about $a$ contains the Taylor disk of radius $3h$ about $a+h$. At $t=a+h$ the derivatives of the Laplace integral are the moments of $(-x)^n$ under $e^{-t x}U(x)\,dx$, dominated by using a slightly smaller parameter still greater than $a$. The Taylor series for displacement $-2h$ has nonnegative integrated terms $\int (2h x)^n e^{-t x}U(x)\,dx/n!$. Convergence of the analytic series and monotone convergence imply finiteness of the integral at $a-h$, a contradiction. Uniqueness of the right-hand germ identifies the continuation with the integral where that integral converges. No assertion about convergence at $0$ is needed.
$\square$

The local Taylor step and global infimum step are `landau_nonneg_laplace` [E1](#mod-E1) and `landau_abscissa_zero` [E1](#mod-E1). Since $|q_c|\le C(1+x)+U$ and the extra term in $J_c$ decays, all $J_c$ have absolutely convergent Laplace transforms on $\operatorname{Re}z>0$. Differentiation there is justified on compact subsets by using a smaller positive real parameter for domination.

### 6.2. Identification and reflection of the divisor

Set $Q_\chi(z)=\sum_c\chi(c)\mathcal L J_c(z)$. It is holomorphic on $\operatorname{Re}z>0$. First on the Euler half-plane and then as a meromorphic identity on $\operatorname{Re}z>0$, we have

<a name="eq:Q"></a>

$$
\tag{5}
Q_\chi(z)=W(z)(D_\chi(1/2+z)-D_{\chi,K}(1/2+z))
-\mathbf 1_{\chi=\mathbf 1}B_0\left(\frac1{z-1/2}+\frac1{z+1/2}\right).
$$

For $0<\operatorname{Re}z<1/2$ the elementary correction is regular and $W$ is nonzero. A zero or pole of $L(s,\chi)$ of nonzero order would give a pole of $D_\chi$, which contradicts [(5)](#eq:Q). The completed Artin functional equation relates $(s,\chi)$ to $(1-s,\bar\chi)$, with nonvanishing gamma and conductor factors in the open strip. Applying the same right-strip result to the dual excludes the left half. Hence all open-strip zeros and poles are on $\operatorname{Re}s=1/2$. This uses signed orders, without yet proving any sign. The corresponding abstract declarations are `Q_holomorphic` [E1](#mod-E1), `continuation_pole_free` [E1](#mod-E1) and `reflected_location` [E1](#mod-E1); in the last the divisor symmetry is a hypothesis.

<a name="sec:poles"></a>

## 7. Pole exclusion and the literal host connection

**Formalization status.**

The centered host adapter, power and phase algebra, harmonic triangle and signed-order contradictions are promoted Stage 3d. Promoted Stage 3e verifies the damped resolvent computation and abstract residue test. The arithmetic shell-to-phase estimate, the unshifted Artin explicit formula and the arithmetic instantiation of the promoted analytic inputs are prose. In particular neither of the Stage 3d–3e capstones alone proves that an actual Artin $L$-function is entire. Tier 1 formalizes Route A for actual Artin Euler products as an implication from the shell bound and the classical Artin record (`regularizedProduct_of_shell_routeA` [H2](#mod-H2), Section [9.3](#sec:tier1)); Route B and the host adapter are unchanged.

### 7.1. Route A: a damped harmonic Laplace test

Compare the two-phase Laplace sign test in ([6](#bib-liu), Sections 6–7) (where the test mass grows like $1/\epsilon$; here the damped harmonic mass grows like $\log(1/\epsilon)$ to match the logarithmic shell bound [(1)](#eq:shell)). Fix nontrivial irreducible $\chi$ of dimension $d$. Choose a nonzero coefficient function $\psi$ in the entry space of a unitary realization, scaled so that $|\psi|\le1$, and set $\mathcal E=\sum_\tau|\psi(\tau)|^2$. Fix any real height $\gamma$. With $0<\epsilon<1/4$ and phases $\omega=1,i$, use

$$
a_\epsilon(u)=\operatorname{harm}(\epsilon,u)=\frac{e^{-\epsilon u}}{1+u},\qquad
w^\omega_\tau(u)=a_\epsilon(u)\big(1+\operatorname{Re}(\omega\psi(\tau)e^{i\gamma u})\big)
\quad(u\ge0).
$$

For finite $Y>0$ form $F^\omega_{\tau,Y}(t)=\int_0^Y b_0(t-Y+u)w^\omega_\tau(u)\,du$. Its right endpoint is $Y+\beta$. In shell $\ell$ a contributing $u$ differs from $Y+\beta-t$ by at most $\beta$. The sup and variation are $O_\beta(e^{-\epsilon\ell}/(1+\ell))$ uniformly in $Y$: differentiate the convolution in $t$ using the finite signed measure $db_0$ including its endpoint jumps, and bound the convolution there by the local sup of $w$. Consequently [(1)](#eq:shell) gives the one-sided upper bound

<a name="eq:harmup"></a>

$$
\tag{6}
\mathcal P(F^\omega_Y)-R(F^\omega_Y)
\le C_{L,\beta}\sum_{\ell\ge0}\frac{e^{-2\epsilon\ell}}{1+\ell}
\le C'_{L,\beta}(1+\log(1/\epsilon)).
$$

This is an upper bound only; a large negative centered correlation is allowed (for instance at a positive order in [(8)](#eq:residue), the phase average is asymptotic to a negative constant times $\log^2(1/\epsilon)$). The last inequality follows by splitting the sum at $1/\epsilon$ and estimating the tail by an integral.

Unfold the centered expression at finite $Y$. Starts corresponding to $u+x$ and $u$ are $Y-u-x$ and $Y-u$. Only the forward prime delay contributes, with overlap $H_\beta(x-j\log p)$, whereas the baseline includes both orders and contributes $B_0(e^{x/2}+e^{-x/2})/N$. The diagonal in start parameters is null. The exact centered read is therefore

$$
\int_{x,u\ge0,\ x+u\le Y}\sum_{c,\tau}
w^\omega_\tau(u+x)w^\omega_{c\tau}(u)J_c(x)\,du\,dx.
$$

It is dominated by $4Ne^{-\epsilon(2u+x)}\sum_c|J_c(x)|$, integrable by Section [6](#sec:location). Let $I_\epsilon^\omega$ denote its limit. We do not pass the uncentered correlation and the trivial moment separately to infinity.

The terms linear in $\psi$ vanish since its group sum is zero. The two-phase mean of $\operatorname{Re}(\omega v)\operatorname{Re}(\omega w)$ is $\operatorname{Re}(v\bar w)/2$. By Schur's lemma the central operator $\sum_c J_c(x)\rho(c)$ acts as $d^{-1}\sum_c\chi(c)J_c(x)$ on the representation space. Thus $\sum_{c,\tau}J_c(x)\bar\psi(\tau)\psi(c\tau)=(\mathcal E/d)\sum_c\chi(c)J_c(x)$. Conjugating inside the real part puts the earlier phase in the factor $e^{-i\gamma x}$; the transform is at $+i\gamma$. This orientation matters for complex characters. See `two_phase` [D2](#mod-D2) and `earlier_phase_orientation` [D2](#mod-D2).

Put $G_0(v)=\int_0^\infty a_v(u)\,du$ and $B_\epsilon=G_0(\epsilon)$. The lag kernel satisfies

$$
K_\epsilon(x)=\int_0^\infty a_\epsilon(u+x)a_\epsilon(u)\,du
=\int_0^\infty \operatorname{weight}(\epsilon,v)e^{-(\epsilon+v)x}\,dv,
\quad \operatorname{weight}(\epsilon,v)=e^{-v}G_0(2\epsilon+v).
$$

This follows by inserting $(1+u+x)^{-1}=\int_0^\infty e^{-v(1+u+x)}\,dv$. The promoted Stage-3e definitions are `harm` [E1](#mod-E1) and `weight` [E1](#mod-E1). The weight has *total mass* at most $1$:

$$
\int_0^\infty\operatorname{weight}(\epsilon,v)\,dv
=\int_0^\infty e^{-2\epsilon u}(1+u)^{-2}\,du\le1 .
$$

A pointwise bound by $1$ is not used and is false near $v=0$ for small $\epsilon$. Let

$$
\mathfrak J_\epsilon[Q;\theta]=\int_0^\infty\operatorname{weight}(\epsilon,v)Q(\epsilon+v+i\theta)\,dv.
$$

Using the absolute Laplace bounds for the exchanges and the above Schur identity gives

<a name="eq:phase"></a>

$$
\tag{7}
\overline I_\epsilon:=\tfrac12(I^1_\epsilon+I^i_\epsilon)
=N\mathfrak J_\epsilon[Q_{\mathbf 1};0]
+\frac{\mathcal E}{2d}\operatorname{Re}\mathfrak J_\epsilon[Q_\chi;\gamma] .
$$

The singular part of the resolvent integral is exact. By Tonelli, its integral weight divided by $\epsilon+v$ is $\int_0^\infty K_\epsilon(x)\,dx$, or the product integral of $a_\epsilon(s)a_\epsilon(u)$ on $s>u\ge0$. Symmetry and a null diagonal give $B_\epsilon^2/2$. Also $B_\epsilon=\int_0^\infty e^{-v}/(\epsilon+v)\,dv$. Below $v=1$ replacing $e^{-v}$ by $1$ changes the integral by at most $1$; the replaced integral is $\log(1/\epsilon)+\log(1+\epsilon)$, and the tail is at most $e^{-1}$. These bounds give $|B_\epsilon-\log(1/\epsilon)|\le2$ in the range used. The promoted Stage-3e declarations are `harmonic_kernel_laplace` [E1](#mod-E1), `weight_bound` [E1](#mod-E1), `half_square_identity` [E1](#mod-E1), and `B_log_bound` [E1](#mod-E1); see also the promoted delay-triangle identity `damped_half_square_delay` [D2](#mod-D2).

Write $m_\chi(\gamma)=\operatorname{ord}_{1/2+i\gamma}L(s,\chi)$ with poles counted negatively. By [(5)](#eq:Q), on the ray $r+i\gamma$, $r>0$, the Laurent singular term is $-W(i\gamma)m_\chi(\gamma)/r$. Its remainder is bounded on the whole ray: near zero by meromorphy and away from zero by absolute Laplace convergence at a fixed smaller positive parameter. The rational trivial term is regular at zero by real zeta nonvanishing at $1/2$. With total weight at most one, integration of a bounded remainder is $O(1)$ uniformly in $\epsilon$. Thus

<a name="eq:residue"></a>

$$
\tag{8}
\overline I_\epsilon=-\frac{\mathcal E}{4d}\,W(i\gamma)m_\chi(\gamma) B_\epsilon^2
+O_{L,\beta,\gamma,\psi}(1).
$$

If the order were negative, the right side would be positive quadratic in $B_\epsilon$, in conflict with the linear upper bound [(6)](#eq:harmup). This is valid at every real height, including zero; the phase average identity does not require disjoint frequencies. The residue and sign implications are `residue_extraction` [E1](#mod-E1), `damped_harmonic_pole_exclusion` [E1](#mod-E1) and `phase_average_order` [E1](#mod-E1). With a nonzero quadratic budget one must keep the multiplier $W(i\gamma)$ in the smoothed threshold, or normalize by $W(i\gamma)B_\epsilon^2$.

### 7.2. Route B: a signed formula with both prime powers

Compare the signed explicit-formula comparison in ([6](#bib-liu), Sections 7–8). For this independent sign argument assume the location result, but not the sign result. Extend the finite reads and moments by the same formulas to real compactly supported BV functions and define

$$
\begin{aligned}
k_c(x)&=\sum_\tau\int F_\tau(t)F_{c\tau}(t+x)\,dt,\\
h_\chi(x)&=\frac1N\sum_c\overline{\chi(c)}k_c(x),
\qquad \widehat f(y)=\int f(t)e^{iyt}\,dt.
\end{aligned}
$$

The identity index will be denoted by $k_1=k_{1_G}$. One has $k_c(-x)=k_{c^{-1}}(x)$ and $h_{\bar\chi}(-x)=h_\chi(x)$. If $P_\chi$ is the orthogonal projection onto the entry space of $\chi$ in $\mathbb C^G$ with counting measure, Schur orthogonality gives

$$
\widehat h_\chi(y)=\frac1N\sum_{c,\tau}\overline{\chi(c)}
\widehat F_{c\tau}(y)\overline{\widehat F_\tau(y)}
=\frac{\|P_\chi\widehat F(y)\|_2^2}{d_\chi} .
$$

Indeed the central convolution weighted by $d_\chi\overline{\chi(c)}/N$ acts as the identity on the $\chi$ entry space and zero on the others. Let $a_\chi$ be the positive integer Artin conductor. Write $\mathcal P_{\mathrm{all}}$ for the sum at all finite Euler factors. At a ramified prime the weight at delay $j\log p$ is the conjugacy average of the uniform probability on $\operatorname{Frob}_p^j I_p$, since composing Frobenius with the inertia averaging projector gives the trace on $V_\chi^{I_p}$. In particular $\mathcal P_{\mathrm{all}}\ge\mathcal P$ for nonnegative $F$. With $k_\infty$ the average of $k_c$ over the complex conjugation class, the formula is

<a name="eq:explicit"></a>

$$
\tag{9}
2(\mathcal P_{\mathrm{all}}-R)=\sum_\chi(\log a_\chi)h_\chi(0)+\mathcal G(F)
-\sum_{\chi,y}m_\chi(y)\frac{\|P_\chi\widehat F(y)\|_2^2}{d_\chi},
$$

where $\gamma_{\mathrm E}$ is independent of the spectral height and

$$
\begin{aligned}
\mathcal G(F)={}&-(\gamma_{\mathrm E}+\log(2\pi))k_1(0)
+\int_0^\infty\frac{e^{-x}k_1(0)-e^{-x/2}k_1(x)}{1-e^{-x}}\,dx\\
&-\int_0^\infty\frac{e^{-x/2}k_\infty(x)}{1+e^{-x}}\,dx .
\end{aligned}
$$

**Derivation and contour control.**

Use the test $\Phi_\chi(s)=\int h_\chi(x)e^{(s-1/2)x}\,dx$ against the completed logarithmic derivative and shift the upward line at $2$ to $-1$. The functional equation and $h_{\bar\chi}(-x)=h_\chi(x)$ give the negative of the original integral on the new line after summing; the residue theorem gives twice the original integral. Poles at $0,1$ of the completed trivial factor contribute $-2R$ on the divisor side. By Mellin inversion and character orthogonality the Euler contribution on the original line, doubled, is $-2\mathcal P_{\mathrm{all}}$; the conductor contribution is $\sum (\log a_\chi)h_\chi(0)$. For $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$ and parity $\eta=0,1$, duplication and the digamma integral give

$$
\begin{aligned}
2\frac{\Gamma_{\mathbb R}'}{\Gamma_{\mathbb R}}(s+\eta)
&=\frac{\Gamma'}{\Gamma}(s)-\log(2\pi)
-(-1)^\eta\int_0^\infty\frac{e^{-sx}}{1+e^{-x}}\,dx,\\
\frac{\Gamma'}{\Gamma}(s)&=-\gamma_{\mathrm E}
+\int_0^\infty\frac{e^{-x}-e^{-sx}}{1-e^{-x}}\,dx .
\end{aligned}
$$

For example, write the difference of the digamma series at $s/2$ and $(s+1)/2$ as a Laplace integral and rescale; the parity term has the displayed minus sign. The sums of the dimension and complex conjugation traces give $k_1$ and $k_\infty$. On the line $2$ the absolute integral for the digamma term is $O(1+\log(1+|s|))$, using $O(|s|x)$ in the numerator below $1/|s|$ and $2e^{-x}$ above. This justifies inversion with the decay of transform products. To compare with the kernels of Section [4](#sec:shell), replace $e^{-x/2}k_c(x)$ by the prime-side product against upper-endpoint measure $e^{-t-x}dt$. Then $z=e^{-t-x}$ is the upper frequency's reciprocal and $z'=e^xz$ is the lower one's. The two measures become $dz\,dx/(1\pm e^{-x})=dz\,dz'/(z'\pm z)$ for $z<z'$. For a single reciprocal interval $[l,h]$ the self product is $(he^{-x}-l)_+$, giving the diagonal formula of Section [4](#sec:shell) by splitting at $\log(h/l)$. For a common profile the parity kernel counts each unordered conjugate-label pair once. This verifies the gamma normalization used for the rational carry. Moving the signed ordinate sum to the right yields [(9)](#eq:explicit) with its minus sign.

For the shift, fix a Brauer factorization into finite-order Hecke factors. For each completed factor the Hadamard logarithmic derivative at $2+iy$ and Stirling's bound give a unit-interval count $O_L(\log(3+|y|))$: the real parts of $1/(2+iy-\rho)$ detect all the nearby ordinates with positive sign. Absolute quotient orders are bounded by those of the factors with absolute Brauer coefficients. Choose horizontal heights in large unit intervals avoiding the factor ordinates by $\gg_L1/\log(3+|y|)$, possible by the count. Subtract the logarithmic derivative at $2+iy$; the far terms are bounded by a sum of inverse squared distances, and the near terms by $O_L(\log^2(3+|y|))$. Hence the horizontal integrals vanish for smooth compact tests. For fixed compact BV $F$, approximate by convolution with smooth compact mollifiers. Their transforms on bounded real-part strips are $O_F((1+|y|)^{-1})$ uniformly by integration by parts on the variation measures. The divisor sum is absolutely convergent by the unit-interval count and this product decay. The Euler side only sees finitely many shifts, and $k_1(0)-k_1(x)$ is half the sum of squared $L^2$ translation distances; it is $O_F(x)$ for small $x$ by the sup and BV bounds. These facts give the BV passage in the finite and archimedean terms. This is a prose use of classical contour theory ([6](#bib-liu), [8](#bib-neukirch), [10](#bib-ik)), not an application of a Lean derivation of the Artin explicit formula. Independent Gaussian numerical checks on both the $C_4$ and wild $S_3$ examples have residual below $2\times10^{-17}$; see Section [A](#sec:appendix).

**The unsmoothed quadratic coefficient.**

Choose $F_\tau^\omega(t)=a(t)(1+\operatorname{Re}(\omega\psi(\tau)e^{-i\gamma t}))$ for $\omega=1,i$, with $a\ge0$ supported in $[0,T]$, uniformly bounded in supremum and total variation after extension by zero. Put $B=\int a(t)\,dt$, $V_2=\int a(t)^2\,dt$. The Fourier sign here addresses $+\gamma$ with the plus-transform convention. In $\widehat F^\omega$ the two waves are $\omega\widehat a(y-\gamma)\psi/2$ and $\bar\omega\widehat a(y+\gamma)\bar\psi/2$, in addition to the constant-label term. Projection removes the cross terms with the constant label vector and the mean of $\omega^2$ is zero, so cross terms between the waves disappear even when they lie in the same block at $\gamma=0$. The two resonances have total $\mathcal E B^2 m_\chi(\gamma)/(2d)$ on the divisor side, using $m_{\bar\chi}(-\gamma)=m_\chi(\gamma)$. The trivial resonance is zero by real zeta nonvanishing. At all nonresonant points the bound $|\widehat a(v)|\le\operatorname{Var}(a)/|v|$ and the unit-interval count bound the divisor remainder by $O(1)$ for fixed $L,\chi,\gamma$. Local finiteness is enough for the finitely many nearby ordinates; no uniform separation from a varying $\gamma$ is asserted.

The conductor cost is $O_L(V_2)$: projecting $F(t)$ at zero delay gives $0\le h_\chi(0)\le k_1(0)/d_\chi$, sufficient here. At small delay $x$, expanding the difference of the envelope and the oscillation in the squared translation distance gives $k_1(0)-k_1(x)=O_\gamma(x+x^2V_2)$: the first term uses the envelope's $L^1$ translation bound and its bounded sup, the second uses the Lipschitz bound on the oscillation. Thus the gamma terms are $O_{L,\gamma}(1+V_2)$. Cauchy–Schwarz bounds $|k_c(x)|\le4NV_2$ uniformly, so omitted finite primes and powers $j\ge3$ cost $O_{L,K}(V_2)$, using $\sum_p(\log p)p^{-3/2}/(1-p^{-1/2})<\infty$. This bound is not used to discard squares. Dividing [(9)](#eq:explicit) by two now gives

<a name="eq:unsmooth"></a>

$$
\tag{10}
\tfrac12\sum_{\omega=1,i}(C_1+C_2-R)(F^\omega)
=-\frac{\mathcal E}{4d}m_\chi(\gamma)B^2+O_{L,K,\psi,\gamma}(1+V_2).
$$

Use $a(t)=\mathbf 1_{[0,T]}(t)/(1+T-t)$. Then $V_2\le1$, $B=\log(1+T)$, and the shell sup and variation of each modulated profile are $O_\gamma((1+\ell)^{-1})$ by differentiation inside the window and the endpoint jumps. Equation [(1)](#eq:shell) gives a separate one-sided upper bound at most $C_{L,\gamma}(1+B)$ for each phase, which contradicts [(10)](#eq:unsmooth) if the order is negative. The promoted `order_nonneg_from_two_phases` [D2](#mod-D2) verifies the implication from the bounds, not the contour step.

### 7.3. Literal adapter into the promoted Artin host

The promoted host consumes left-anchored `TwoSlotPacket.smooth` [P1](#mod-P1), with envelope $1/(1+t)$ at $u_0=1$. Applying a right-shell estimate to that unreflected envelope would pay $O(T)$ near the left endpoint. Instead set $F^r_\tau(t)=F_{\tau^{-1}}(T-t)$. In the delayed read, change $t$ to $T-t-j\log p$ and invert the labels; the pair becomes a right translation $\alpha\mapsto\alpha c^j$. This equals $\alpha\mapsto(\alpha c\alpha^{-1})^j\alpha$ with the prime's original $c$. Reindex the central class probabilities by conjugation separately for each $\alpha$. Thus every power correlation agrees, in particular the promoted `correlationPowers` [QF](#mod-QF). The two moments transform to $e^{T/2}M_-$ and $e^{-T/2}M_0$, preserving `trivialMassTerm` [PC](#mod-PC). These are `reflected_primeCorrelation` [D2](#mod-D2) and `reflected_trivialMass` [D2](#mod-D2); no assumption that time reversal alone is invariant is needed.

The reflected envelope has the preceding harmonic shell bound. With $T=n+1$, the resulting instance of [(1)](#eq:shell) gives `ReflectedShellInput` [D2](#mod-D2). Conjugation invariance gives `StageShellInput` [D2](#mod-D2) by `shell_of_reflected` [D2](#mod-D2). Drop the nonnegative powers $j\ge3$; the centered cost is at most $C(1+B)$. Choose $n$ after the tolerance so that this is at most $\mathrm{tol}\,B^2$. The shape error is zero on the original exact target, and its profile energy is at most $4N$. The local-read certificate of Section [3](#sec:join), with zero filler and read rate $\lambda=M_0/N$, constructs `Shtukas.Stage3a.MinimalCorrelationHost` [P2](#mod-P2) at zero excess coefficient $\kappa=0$. The precise path is

$$
\text{reflected shell}\longrightarrow\text{centered packet at }\kappa=0\ (\lambda=M_0/N)
\longrightarrow\text{minimal host}\longrightarrow\text{Artin conclusion}.
$$

The names are `minimalHost_of_stage3d_shell` [D2](#mod-D2) and `artin_of_stage3d_shell` [D2](#mod-D2); the proof term of `artin_of_stage3d_shell` [D2](#mod-D2) literally invokes `Shtukas.Stage3a.artin_of_host` [P2](#mod-P2). The call passes `ArtinInput` [P1](#mod-P1) and `BrauerResidueInput` [QF](#mod-QF) unchanged. This formal route uses the promoted shifted spectral/contour interfaces (which include off-line nonvanishing in their premises; see Section [9](#sec:ledger)); it does not require [(10)](#eq:unsmooth) as an additional premise or claim that the unshifted calculation instantiates all those Lean interfaces. Both routes agree in their normalization and retain squares.

For clarity, the exact smooth thresholds for the following pure witnesses are $\mathcal E/(4d)$, not the general step thresholds. On $S_3$ use $\psi(\tau)=e^{2\pi i\tau(0)/3}$ on the natural three-point action; $\mathcal E=6,d=2$ gives $3/4$. On the $4$ of $A_5$, use fifth roots of unity on the five-point action, in its augmentation space. Then $\mathcal E=60,d=4$, giving $15/4$. For the $3a$ rotational representation take a unit icosahedral vertex $v$ and an orthonormal pair $u,w$ of real vectors in $v^\perp$. The projection of $gv$ to that plane vanishes at the two poles; at the ten other vertices its squared norm is $4/5$, since $v\cdot gv=\pm1/\sqrt5$. This follows from the vertex coordinates given by cyclic permutations of $(0,\pm1,\pm(1+\sqrt5)/2)$, normalized. Thus $\psi(g)=(\sqrt5/2)(u\cdot gv+iw\cdot gv)$ has squared mass $50$ over the group, and $50/(4\cdot3)=25/6$. Composing with conjugation by an odd permutation exchanges the two $5$-cycle classes and gives the other $3$-dimensional block.

These computations recover the witness-specific gates of `posDef_of_a5_smooth_agreement` [A2](#mod-A2) and `posDef_a5_smooth_packets` [P1](#mod-P1) under their detection hypotheses. In the promoted real test at height zero one real component suffices, retaining at least half the negative quadratic form; its coefficient is $1/2$ instead of $1/4$, giving the same margin (see `PureSignal.smooth_real_gap` [A2](#mod-A2)). No $5$ or other nontrivial block is omitted in the holomorphy proof: $\kappa=0$ also clears the ordinary positive matrix-coefficient threshold for every such block.

### 7.4. Completion of the holomorphy conclusion

Either sign test rules out poles in the open strip for each nontrivial irreducible. Brauer induction expresses its function as a signed product of finite-order Hecke functions; the Euler product gives no zero or pole to the right of $1$. The Hecke boundary theorem gives nonvanishing on $\operatorname{Re}s=1$ except for trivial simple poles at $1$, and their signed multiplicity is $\langle\chi,\mathbf 1\rangle=0$ by Frobenius reciprocity. Hence the completed functional equation excludes poles on the left, including $\operatorname{Re}s=0$; reciprocal gamma factors are entire. The trivial representation is the rational zeta function. For Dedekind zeta, factor the appropriate permutation representation of a Galois closure; all nontrivial factors have the location just proved. More generally Artin induction identifies an Artin function over a number field with that of the induced representation over $\mathbb Q$, and Frobenius reciprocity excludes a trivial constituent for a nontrivial source irreducible. These are classical transfer steps, not additional conclusions from an unsigned finite numerical check.

<a name="sec:interval"></a>

## 8. Interval height recovery via the aggregate conductor kernel

**Formalization status.**

The counterexample, the conductor-kernel implication from local and character identities, and the interval self-cost are promoted Stage 3d. The signed formula and construction of the local ramification data and conductors in its number-field application are classical prose inputs. The sign used here has already been obtained in Section [7](#sec:poles); no carry inequality for flat envelopes is needed. Tier 1 does not formalize this section.

**Remark 8.1 (Repair #2: failure of an individual conductor bound in an earlier draft).**

In an earlier, unpublished draft of this project we incorrectly used the pointwise inequality $h_\chi(0)\le d_\chi k_1(0)/N$. That bound is false. On $C_4=\operatorname{Gal}(\mathbb Q(\zeta_5)/\mathbb Q)$ label elements by $0,1,2,3$, and put $F_0=F_2=a$, $F_1=F_3=0$, with $a\ge0$ and $\int a^2=1$. The correlation vector at zero is $(2,0,2,0)$. For the quadratic sign $\chi(j)=(-1)^j$, of conductor $5$, we have $h_\chi(0)=1>1/2=d_\chi k_1(0)/N$. The projection identity gives positivity of $h_\chi(0)$, not that each is bounded by its regular-character share. This counterexample is `conductor_individual_counterexample` [D2](#mod-D2).

<a name="prop:conductor"></a>

**Proposition 8.2 (Aggregate Artin conductor inequality).**

For $F\ge0$ define the aggregate conductor kernel $K(c)=N^{-1}\sum_\chi\overline{\chi(c)}\log a_\chi$. Then $K(c)\le0$ for $c\ne1_G$, $K(1_G)=\delta_L$, and

$$
\sum_\chi(\log a_\chi)h_\chi(0)=\sum_c K(c)k_c(0)\le\delta_L k_1(0).
$$

*Proof.*

At a prime $p$ of the base fix a decomposition group and its lower-numbered ramification groups $G_i$ for $i\ge0$, with $G_0$ inertia. The local Artin conductor formula ([9](#bib-serre), [8](#bib-neukirch)) gives

$$
f_p(\chi)=\sum_{i\ge0}\frac{|G_i|}{|G_0|}\big(d_\chi-\dim V_\chi^{G_i}\big)
=\frac1{|G_0|}\sum_{i\ge0}\sum_{\sigma\in G_i}(d_\chi-\chi(\sigma)).
$$

The sum is effectively finite. Multiply by $\log p$ and sum in $p$ for $\log a_\chi$. For $c\ne1_G$, the dimension coefficient disappears because $\sum_\chi d_\chi\overline{\chi(c)}$ is the regular character (zero there). The remaining paired sums are the negative of column orthogonality: $\sum_\chi\bar\chi(c)\chi(\sigma)=|C_G(c)|$ if $\sigma$ is conjugate to $c$, and zero otherwise. In particular, writing $[c]$ for that conjugacy class,

$$
K(c)=-\frac{|C_G(c)|}{N}\sum_p\frac{\log p}{|G_0|}\sum_{i\ge0}|G_i\cap[c]|\le0
\quad(c\ne1_G).
$$

Each higher group, including wild inertia and all $i\ge1$, has the same sign; replacing inertia by a tame quotient is unnecessary and would in general change the value. At the identity the conductor–discriminant identity $\prod_\chi a_\chi^{d_\chi}=|\operatorname{disc}L|$ gives $K(1_G)=\delta_L$. Finally interchanging the finite character and label sums gives the asserted equality, and $k_c(0)\ge0$ gives the inequality.
$\square$

This is the exact repair: in $\mathbb Q(\zeta_5)$ the kernel is $(3/4,-1/4,-1/4,-1/4)\log5$, and the negative off-identity term is genuinely used. See `conductor_off_identity` [D2](#mod-D2) and `conductor_cost_repaired` [D2](#mod-D2). The latter takes real finite kernel/column identities as data; it is not a formal construction of arbitrary Artin conductors.

### 8.1. Exact self-cost and flat windows

In [(9)](#eq:explicit) the spectral sum is now nonnegative. The parity integral is subtracted with a nonnegative integrand for nonnegative $F$, and the omitted-prime reads are nonnegative. Proposition [8.2](#prop:conductor) therefore yields

<a name="eq:recovered"></a>

$$
\tag{11}
2(\mathcal P(F)-R(F))\le
(\delta_L-\gamma_{\mathrm E}-\log(2\pi))k_1(0)
+\int_0^\infty\frac{e^{-x}k_1(0)-e^{-x/2}k_1(x)}{1-e^{-x}}\,dx .
$$

For disjoint intervals within a given label the $k_1(0)$ terms are all self terms. In $k_1(x)$ any cross terms are nonnegative, so dropping them in the subtracted term gives an upper bound. For one interval $[t,t+\beta)$ of prime-side height $h$, let $r_0=e^{-\beta}$ and $d_0=1-r_0$. Its self terms are

$$
k_1(0)=h^2e^{-t}d_0,\qquad e^{-x/2}k_1(x)=h^2e^{-t}(e^{-x}-r_0)_+.
$$

The integrand of [(11)](#eq:recovered), divided by $h^2e^{-t}$ for a nonzero height, is $r_0$ for $0<x<\beta$ and $d_0e^{-x}/(1-e^{-x})$ for $x\ge\beta$. Its integral is exactly $\beta r_0-d_0\log d_0$ by the primitive $d_0\log(1-e^{-x})$ on the tail (`interval_self_cost` [D2](#mod-D2)). Thus

<a name="eq:interval"></a>

$$
\tag{12}
C_1(F)+C_2(F)-R(F)\le\mathcal P(F)-R(F)\le\sum_i h_i^2e^{-t_i}c_L(\beta_i)
$$

with precisely the coefficient in Theorem [1.1](#thm:main). There is no restriction $\beta_i\le1/8$ in this recovered inequality. The conductor step did not enlarge its constant. This recovers the interval coefficient of ([6](#bib-liu), Theorem 2.1) without using that theorem to prove [(1)](#eq:shell).

For a smooth unit taper on both ends of a flat envelope of length $T$, the mass is $B=T+O(1)$, $V_2=O(T)$, and the extension has bounded envelope variation. The translation estimate used for [(10)](#eq:unsmooth), now in [(11)](#eq:recovered), gives for each phase a one-sided bound $C_1+C_2-R\le C_{L,\gamma}(1+T)$ and normalized excess at most $C'_{L,\gamma}/T$ for large $T$. This is a one-sided upper bound on the *correlation*, not an assertion about the raw filtered-presentation price for the flat family. That price may remain quadratic; the cofinal arithmetic construction used the harmonic family. This proves the interval conclusion and completes the main conditional theorem.

<a name="sec:ledger"></a>

## 9. Formalization ledger and exact remaining boundary

This public release uses Lean `v4.37.0-rc2` with Mathlib pinned at `9f5e3ee2890d150b4b0cd169c90365256c03287b` (`autoImplicit = false`, `relaxedAutoImplicit = false`, `weak.linter.mathlibStandardSet = false`). This checkout contains **99** `Shtukas` submodules plus the umbrella `Shtukas.lean`: the exact self-contained local import closure of Stages 1–3g with the de-obfuscated `v746865` core (56 modules), the 35 Tier 1 modules, and the eight Tier 1 positivity modules. Table [4](#tab:audit) counts printed axiom probes in the eleven supplied stage transcripts under `audits/`, including generated auxiliaries (3,302 matched rows representing 3,296 distinct constant names across the eleven logs), not authored theorems, unique constants across batches, or coverage of all imported definitions. Every matched row reports a subset of $\{\mathtt{propext},\mathtt{Classical.choice},\mathtt{Quot.sound}\}$. The transcripts were regenerated on this exact 99-module checkout; for its fresh isolated cold build, the full `Kernel.Environment.replay` verification, and the comparison of the 91 earlier modules with the library before its modules were renamed for publication, see `audits/AUDIT_SUMMARY.md`.

<a name="tab:audit"></a>

**Table 4.** Recorded stage axiom probes for modules included in this 99-module release.

| Stage | Module keys | Recorded probes | Axioms |
| --- | --- | ---: | --- |
| 1 | A1, A2 | 148 | standard |
| 2 | B1, B2 | 386 | standard |
| 3a | P1, P2 | 276 | standard |
| 3b | J1, J2 | 274 | standard |
| 3c | F1, F2 | 229 | standard |
| 3d | D1, D2 | $57+72=129$ | standard |
| 3e | E1, E2 | $65+104=169$ | standard |
| 3f | G1, G2 | $93+123=216$ | standard |
| 3g | N1, N2 | $172+72=244$ | standard |
| Tier 1 | T0–T3, H1–H3, I1–I5, and 23 further modules | 1,068 | standard |
| Positivity | W1–W8 | 163 | standard |
| Total | 11 logs | 3,302 (3,296 distinct names) | standard |

"Standard" means the transitive axiom set is a subset of $\{\mathtt{propext},\mathtt{Classical.choice},\mathtt{Quot.sound}\}$, not that every entry uses all three. For example, 147 Stage-1/Option-4 public entries correspond to 148 printed probes including one Stage-1 compatibility entry, and the Stage-2 count includes 377 entries in the Stage-2 namespace. The Tier 1 transcript has one row for each distinct public constant of the 35 Tier 1 modules, and the positivity transcript one row for each distinct public constant of its eight modules. The static smoke test `paper/verify_standalone.py` checks toolchain, Lake/Mathlib pins, local imports, forbidden-token patterns, pinned file SHA-256 digests, source-indexed paper citations, recorded stage transcripts, and boundary sentinels; it neither runs a Lean build nor certifies proof terms or the mathematical correctness of prose.

### 9.1. Module and declaration index

The following are exact module names. Paths in this release are obtained by replacing dots in the module name by slashes and adding `.lean` under `lean/`. A citation displays a declaration and its module key; nonqualified names are relative to that module's namespace, with nested names as printed. Namespaces are named after the part of the development they belong to (`Option4` for Stage 1, `Stage2`, `Stage3a`–`Stage3i` and `Tier1` for the later stages, and `AlpogeCore`, `FrontA`, `FrontB`, `TrackB`, `Pruning`, `SevenField`, `ArtinFlow` and `ArtinCritical` for the supporting interfaces); these names are labels and carry no mathematical meaning. The two upstream external anchors (`O0`, `AL`) are cited for provenance only and are not imported by this Lean project.

<a name="tab:modules"></a>

**Table 5.** Main batch, cited Tier 1, and external reference modules.

| Key | Module |
| --- | --- |
| A1 | <a name="mod-A1"></a>`Shtukas.Option4Stage1Adapter` |
| A2 | <a name="mod-A2"></a>`Shtukas.Option4ScalarArtinGate` |
| B1 | <a name="mod-B1"></a>`Shtukas.Stage2WidthAndFlatAdapter` |
| B2 | <a name="mod-B2"></a>`Shtukas.Stage2HeightBridge` |
| P1 | <a name="mod-P1"></a>`Shtukas.Stage3aTwoSlotPacketBridge` |
| P2 | <a name="mod-P2"></a>`Shtukas.Stage3aMinimalArtinHost` |
| J1 | <a name="mod-J1"></a>`Shtukas.Stage3bJointNeutralRead` |
| J2 | <a name="mod-J2"></a>`Shtukas.Stage3bFiniteWindowS3Prototype` |
| F1 | <a name="mod-F1"></a>`Shtukas.Stage3cSingleRateFolding` |
| F2 | <a name="mod-F2"></a>`Shtukas.Stage3cNonScalarAshiAndS3Gate` |
| D1 | <a name="mod-D1"></a>`Shtukas.Stage3dComplementaryFiltration` |
| D2 | <a name="mod-D2"></a>`Shtukas.Stage3dHarmonicPoleContradiction` |
| E1 | <a name="mod-E1"></a>`Shtukas.Stage3eLandauLaplaceERH` |
| E2 | <a name="mod-E2"></a>`Shtukas.Stage3eUnshiftedScalarCarry` |
| G1 | <a name="mod-G1"></a>`Shtukas.Stage3fScalarBlockPresentation` |
| G2 | <a name="mod-G2"></a>`Shtukas.Stage3fScalarBlockMinkowskiAndNeutral` |
| N1 | <a name="mod-N1"></a>`Shtukas.Stage3gArtinEulerFactors` |
| N2 | <a name="mod-N2"></a>`Shtukas.Stage3gArtinHostBridge` |
| T0 | <a name="mod-T0"></a>`Shtukas.Tier1ShellInterface` |
| T1 | <a name="mod-T1"></a>`Shtukas.Tier1` |
| T2 | <a name="mod-T2"></a>`Shtukas.Tier1Concrete` |
| T3 | <a name="mod-T3"></a>`Shtukas.Tier1Indicator` |
| H1 | <a name="mod-H1"></a>`Shtukas.Stage3hZeta` |
| H2 | <a name="mod-H2"></a>`Shtukas.Stage3hRouteAArtinGRH` |
| H3 | <a name="mod-H3"></a>`Shtukas.Stage3hRouteALocation` |
| I1 | <a name="mod-I1"></a>`Shtukas.Stage3iComparisonData` |
| I2 | <a name="mod-I2"></a>`Shtukas.Stage3iFiniteListToEq4` |
| I3 | <a name="mod-I3"></a>`Shtukas.Stage3iBVRandomizationToShell` |
| I4 | <a name="mod-I4"></a>`Shtukas.Stage3iProfileSpace` |
| I5 | <a name="mod-I5"></a>`Shtukas.Stage3iStepProfiles` |
| W1 | <a name="mod-W1"></a>`Shtukas.Tier1PivotOverlap` |
| W2 | <a name="mod-W2"></a>`Shtukas.Tier1SlotOverlap` |
| W3 | <a name="mod-W3"></a>`Shtukas.Tier1EnergyAssembly` |
| W4 | <a name="mod-W4"></a>`Shtukas.Tier1Correlation` |
| W5 | <a name="mod-W5"></a>`Shtukas.Tier1GammaComparison` |
| W6 | <a name="mod-W6"></a>`Shtukas.Tier1GammaForm` |
| W7 | <a name="mod-W7"></a>`Shtukas.Tier1ContactForm` |
| W8 | <a name="mod-W8"></a>`Shtukas.Tier1EnergyComparison` |
| O0 | <a name="mod-O0"></a>`OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchCrossing` (external) |
| AL | <a name="mod-AL"></a>`P.M32461` (external; Alpöge–anon–Claude, *project-zeros*) |

<a name="tab:support"></a>

**Table 6.** Supporting interfaces included in the 99-module release and cited in the paper.

| Key | Module |
| --- | --- |
| A0 | <a name="mod-A0"></a>`Shtukas.AlpogeStage1Spec` |
| B0 | <a name="mod-B0"></a>`Shtukas.AlpogeStage2Flat` |
| BM | <a name="mod-BM"></a>`Shtukas.TrackBScalarMean` |
| BU | <a name="mod-BU"></a>`Shtukas.TrackBUnifiedBridge` |
| S7 | <a name="mod-S7"></a>`Shtukas.FrontAMinimalV746865Seven` |
| S8 | <a name="mod-S8"></a>`Shtukas.FrontAMinimalV746865` |
| BO | <a name="mod-BO"></a>`Shtukas.FrontBBrauerOrderCore` |
| PC | <a name="mod-PC"></a>`Shtukas.FrontBPrimeCorrelation` |
| EF | <a name="mod-EF"></a>`Shtukas.FrontBExplicitFormula` |
| QF | <a name="mod-QF"></a>`Shtukas.FrontBPhase4QuantizedArtinShortcut` |

- **1–2: normalization and price.** `crossingLowerBound_iff_oaiNoCrossing` [A1](#mod-A1), `artin_of_primitive_mass` [A2](#mod-A2), `MinimalLiouvilleFlat` [B0](#mod-B0), `normalizedGaussian_eq_crofton` [B1](#mod-B1), `scalarSystem_of_oaiColdPrice` [B2](#mod-B2), `common_test_nontrivial` [B2](#mod-B2). The scalar constructor starts from its comparison premise.
- **3a–3c: joint host and finite certificates.** `CofinalPackets` [P1](#mod-P1), `MinimalCorrelationHost` [P2](#mod-P2), `GaloisRealization.project` [P2](#mod-P2), `scalar_volume_cancels` [J1](#mod-J1), `rotation_fiber_zero` [J2](#mod-J2), `FoldWindow.pack` [F1](#mod-F1), `S3_step_certificate` [F2](#mod-F2). The finite budget port is not the construction of a cofinal family.
- **3d: repairs and adapters.** `normalized_cost` [D1](#mod-D1), `probe_metric_obstruction` [D1](#mod-D1), `common_uniform_interval` [D1](#mod-D1), `artin_of_stage3d_reflected_shell` [D2](#mod-D2), `conductor_cost_repaired` [D2](#mod-D2), `interval_self_cost` [D2](#mod-D2). The shell estimate for actual primes is still an input of the host adapter.
- **3e: analytic and carry implications.** `landau_abscissa_zero` [E1](#mod-E1), `phase_average_order` [E1](#mod-E1), `landau_rational` [E2](#mod-E2), `sampling_from_count` [E2](#mod-E2), `carry_self_energy_tendsto_zero` [E2](#mod-E2), `ramified_descent_exact` [E2](#mod-E2). Both modules share namespace `Shtukas.Stage3e`.
- **3f: all-scalar-block collapse and Minkowski short rows.** `Chains.presentation` [G1](#mod-G1), `Chains.retained` [G1](#mod-G1), `equation_two` [G1](#mod-G1), `replicated_comparison` [G1](#mod-G1), `scalar_rate` [G1](#mod-G1), `scalar_rate_limit` [G1](#mod-G1), `promoted_shell` [G1](#mod-G1), `scalar_minkowski` [G2](#mod-G2), `every_high_band` [G2](#mod-G2), `consecutive_cover` [G2](#mod-G2), `neutral_two_tests` [G2](#mod-G2), `all_scalar_volume_comparison` [G2](#mod-G2). Both modules share namespace `Shtukas.Stage3f`.
- **3g: number-field Euler factors and conditional transfer.** `IsEulerFactor.unique` [N1](#mod-N1), `frobeniusWeight` [N1](#mod-N1), `regularizedProduct_of_irreducible` [N1](#mod-N1), `frobeniusWeight_isFrobeniusWeights` [N2](#mod-N2), `character_classSeriesTerm_frobeniusWeight` [N2](#mod-N2), `regularizedProduct_of_stage3d` [N2](#mod-N2), `regularizedArtinHolomorphy_of_stage3d` [N2](#mod-N2), `regularizedArtinGRH_of_stage3d` [N2](#mod-N2). Both modules share namespace `Shtukas.Stage3g`; the last three theorems take the host inputs as hypotheses and do not construct them.
- **Tier 1: fixed comparison to RH and the Artin statements.** `SC` [T2](#mod-T2), `Rules` [T2](#mod-T2), `FullCarry` [T2](#mod-T2), `riemannHypothesis` [T2](#mod-T2), `regularizedArtin` [T2](#mod-T2), `indicator_nonneg` [T2](#mod-T2), `artinHolomorphy_of_comparison` [T1](#mod-T1), `backwardShellBound_of_comparison` [I2](#mod-I2), `riemannHypothesis_of_shell` [H1](#mod-H1), `regularizedArtinGRH_of_shell_routeA` [H2](#mod-H2), `BackwardShellBound` [T0](#mod-T0). The first three are hypotheses and are not constructed; Section [9.3](#sec:tier1) gives the complete ledger and Section [9.4](#sec:status) their mathematical status.
- **Tier 1, positivity: the comparison from the Weil energy.** `energyE` [W8](#mod-W8), `SC_of_energyE_nonneg` [W8](#mod-W8), `comparison_margin_eq` [W8](#mod-W8), `exists_energy_form` [W8](#mod-W8), `riemannHypothesis_of_energy_nonneg` [W8](#mod-W8), `pivotOverlap` [W1](#mod-W1), `pivotOverlap_multi` [W1](#mod-W1), `slot_overlap` [W2](#mod-W2), `slot_overlap_multi` [W2](#mod-W2), `margin_eq` [W3](#mod-W3), `integrableOn_delayIntegrand` [W4](#mod-W4), `sum_gammaE_le` [W5](#mod-W5), `exists_gamma_form` [W6](#mod-W6), `exists_contact_form` [W7](#mod-W7). `SC_of_energyE_nonneg` has positivity of the fixed energy on steps as its only hypothesis, and that positivity is not proved; Section [9.3](#sec:tier1) describes the batch.

### 9.2. Exact Lean-vs-prose input ledger and claim-strength limitations

Below we state precisely what the Stage 1–3g modules prove, what hypotheses their abstract records assume, and which number-field and classical inputs remain prose. These interfaces predate Tier 1. The premise ledger of the Tier 1 chain is Section [9.3](#sec:tier1), and no input of the host route described here may be substituted for the hypotheses listed there. Lean does not prove Theorem [1.1](#thm:main) or *ASHI* Theorem 8.4, and it proves the shell bound for actual number fields only as the Tier 1 implication from hypotheses that are not constructed in Lean.

**Module-by-module input disclosure.**

1. **Stage 3f Minkowski and neutral substitution (`G2`).** `scalar_minkowski` [G2](#mod-G2) is the real sup-norm cube theorem for a countable discrete additive subgroup of $\mathbb R^e$ with a supplied fundamental domain and positive covolume; `every_high_band` [G2](#mod-G2) assumes the eventual log-covolume equality and eventual pole-sum lower bound. The fractional ideal, its Minkowski embedding, Chebotarev, and the complex-disc constant remain prose. `consecutive_cover` [G2](#mod-G2) is a real floor/interval lemma, not existence of split primes or a theorem about residue digits; `tile_squeeze` [G2](#mod-G2) assumes both cost bounds, and `zero_flag` [G2](#mod-G2) is a tap identity. The records `Substitution` and `Calibration` supply, for every positive tolerance, a cofinal sequence, finite extra sets, costs/reads, vanishing fee, $O(1/P)$ recovery, $O(\log P)$ aggregate scale, small-place/resonance/recession bounds, finite averaging, predictor price/fee, loss split, small overlap, old bands, and graph/scaled-determinant inequalities (with no primality field). `all_scalar_volume_comparison` [G2](#mod-G2) assumes `cells` and such `Calibration` for every $\epsilon>0$ and concludes `ScalarComparison` for given functions and totals in the unit-pivot/unit-determinant case, without calling `scalar_minkowski` [G2](#mod-G2) to build those records. `Alignment` rearranges layer sums from ordered exponents, a Boolean component relation, and real different data, not Fontaine rings.
1. **Stage 3f scalar presentation and shell wiring (`G1`).** `equation_two` [G1](#mod-G1) assumes `ScalarComparison` and the energy identity; `replicated_comparison` [G1](#mod-G1) additionally takes exact reindexings (after deleting identically zero merge minima and complementary terminals, as stated in Section 4.2). `norm_bill_limit` [G1](#mod-G1) proves an abstract model limit rather than bounding the constructed rows. `equation_four` [G1](#mod-G1) assumes toleranced read, rate, self, residue, and norm estimates. `promoted_shell` [G1](#mod-G1) consumes `ShellQuadrature` for every unit packet with envelope control; it does not invoke `equation_four` [G1](#mod-G1), `replicated_comparison` [G1](#mod-G1), or `G2` (indeed `G2` imports `G1`, not vice versa, and neither imports `E2`). The finite-list rounding/limits, BV randomization, covariance budgeting, and actual quadrature witnesses remain prose in these modules (Tier 1 formalizes the finite-list limits and the BV reduction separately, Section [9.3](#sec:tier1)), alongside the upstream *ASHI* Sections 4–7 and 8.3–8.6 infrastructure.
1. **Stage 3d shell adapter and Stage 3a Artin host (`D2`, `P1`, `P2`, `PC`, `EF`, `BO`, `QF`).** `StageShellInput` [D2](#mod-D2) asserts uniform boundedness of the full centered prime read on left unit packets $T=n+1$ by $C\sum_{\ell<n+2}(1+\ell)A(n,\ell)^2$ with $0\le A(n,\ell)\le M/(1+\ell)$ (not a construction of BV norms or general [(1)](#eq:shell)); `ReflectedShellInput` [D2](#mod-D2) implies it by centrality. Feeding this into `artin_of_stage3d_shell` [D2](#mod-D2) produces a `MinimalCorrelationHost` [P2](#mod-P2) at $\kappa=0$, but the Artin conclusion additionally requires `ArtinInput` [P1](#mod-P1), `BrauerOrderData` [BO](#mod-BO), `BrauerResidueInput` [QF](#mod-QF), representation character equality, irreducibility, and nontriviality. Specifically, `ArtinInput` [P1](#mod-P1) bundles unitary Fourier data, `ClassLogDerivatives` [PC](#mod-PC), nonnegative prime weights of mass $\le1$, centrality, `SpectralInput` [EF](#mod-EF) (packet Poisson and perturbation estimates), `PrimeContourInput` [EF](#mod-EF) (shifted contour identity, tilt, lower bound, and small-prime comparison), and matching Brauer data with residue inputs for every block; in particular `BrauerOrderData.Xi_nonzero` is an explicit GRH-type off-line nonvanishing premise for each completed factor. The conclusion is positivity of `D.theta` and existence of an entire function agreeing with the supplied signed product on $\operatorname{Re}s>1$ whose zeros in $\operatorname{Re}s>0$ lie on $\operatorname{Re}s=1/2$, not a Lean construction of a number-field Artin $L$-function. Prose Section [6](#sec:location) addresses location without assuming off-line nonvanishing: for a one-dimensional Hecke character of a subgroup, induce to $G$, decompose into irreducibles, apply the open-strip location argument to the signed divisor sum, and use classical boundary nonvanishing, completion, and reflection (which does not assume Artin holomorphy); no Lean derivation of the remaining analytic fields of `ArtinInput` [P1](#mod-P1) from the earlier stages is provided here, and Stage 3g's `FrobeniusAnalyticInput.toArtinInput` [N2](#mod-N2) only assembles supplied analytic fields with the proved Frobenius weight and centrality fields.
1. **Stage 3g: number-field Euler factors and conditional transfer.** Lean proves existence and uniqueness of the inertia-invariant local determinants, their direct-sum rule, and the reduction to nontrivial irreducibles and the trivial character (`regularizedProduct_of_irreducible` [N1](#mod-N1)). For Galois $M/\mathbb Q$, the host weights are uniform on the arithmetic Frobenius class at unramified primes and zero at ramified primes. Lean proves the weight and centrality conditions and the unramified trace coefficients (`character_classSeriesTerm_frobeniusWeight` [N2](#mod-N2)), not the full Euler-product identification. `Stage3dRationalHost` [N2](#mod-N2) assumes the reflected shell bound, Fourier, class-log-derivative, spectral, contour, zero-sum and block Brauer/residue data for every such field. For each nontrivial irreducible it also requires matching Brauer character and residue data and equality of the full Euler product, including ramified factors, with the signed product on $\operatorname{Re}s>1$. The auxiliary functions are assumed zero-free for $\operatorname{Re}s>1/2$ and the completed factors off the critical line. These are already GRH-type inputs; the host argument establishes nonnegative signed orders on the line, rather than assuming cancellation of poles there. `regularizedArtinHolomorphy_of_stage3d` [N2](#mod-N2) and `regularizedArtinGRH_of_stage3d` [N2](#mod-N2) additionally assume transfer to rational models (`ArtinInductionToRat` [N1](#mod-N1)); the coinduced variant proves equality of invariant dimensions but still assumes Euler-product transfer. Only the GRH theorem takes separate RH for rational zeta. Neither theorem constructs the host or formalizes the prose deduction of its analytic premises.
1. **Stage 3e analytic/carry engine and Stage 3d conductor kernel (`E1`, `E2`, `D2`).** In `E1`, Landau's theorem requires measurable nonnegative data, one integrable damp, and analytic continuation matching a right germ; the pole test assumes the ray remainders and averaged upper bound. In `E2`, `Sample` [E2](#mod-E2) is a finite indexed family of actual Mathlib `riemannZeta` zeros with positive real parts and supplied cardinality, gap, height, and reciprocal-row bounds; `carry_self_energy_tendsto_zero` [E2](#mod-E2) assumes two paired lists per bucket at $K=C(k+1)$ with real parts summing to $1$ and an eventual grouped explicit-formula identity for a supplied $W_{\mathbb Q}$ (no RH is assumed in that theorem, while the actual zero counts, zero-free region, and explicit formula remain classical prose inputs). `ramified_descent_exact` [E2](#mod-E2) assumes the local contact and different-sum identities. In `D2`, `conductor_individual_counterexample` [D2](#mod-D2) proves a finite `Fin 4` counterexample, `conductor_cost_repaired` [D2](#mod-D2) derives the aggregate bound from supplied finite kernel, column, and discriminant identities (not a Lean construction of wild conductors), and `interval_self_cost` [D2](#mod-D2) integrates an already split self-term.

**Adversarial claim-strength limitation on two abstract adapters.**

Two Lean adapter interfaces in Stage 3f are purely bookkeeping implications whose hypotheses are, in the abstract, no weaker than their conclusions without external arithmetic provenance:

- `ShellQuadrature x y b` in `G1` is logically equivalent to $x-y\le b$: take one point with weight $w=1$, $p=x$, $r=y$, and $\mathrm{cost}=b$, since no normalization or arithmetic provenance of the arrays is enforced by the type.
- In `G2`, writing the target inequality of `all_scalar_volume_comparison` [G2](#mod-G2) as $\mathrm{out}\le\mathrm{rate}+c-\mathrm{paid}+\mathrm{leaf}+\mathrm{norms}$, any real tuple satisfying that inequality trivially satisfies existential `Calibration` at every $\epsilon>0$: take $\mathrm{places}=\emptyset$, zero weights and reads, one sample, $\mathrm{cost}=0$, $\mathrm{reduced}=\mathrm{rate}$, $\mathrm{markers}=-\mathrm{rate}$, $\mathrm{leafContact}=-\mathrm{rate}-\mathrm{leaf}$, $\mathrm{determinant}=\mathrm{norms}-\mathrm{paid}$, all other correction/loss fields zero, and for every $\eta>0$ set $\mathrm{period}(n)=n+1$ with empty extras and zero star costs/reads/scales/fees/bounds. Because no field enforces $\mathrm{leafContact}\ge0$ or arithmetic provenance, existential calibration at all tolerances is not by itself a weaker arithmetic hypothesis than the comparison.

These interfaces record how the algebraic terms assemble once arithmetic data are supplied; they do not prove feasibility of calibration or quadrature. This limitation does not affect the independent Minkowski (`scalar_minkowski`), analytic Landau/Laplace/carry (`E1`, `E2`), filtration/conductor (`D1`, `D2`), or Stage 1–3c results.

**Summary of prose arithmetic and classical inputs.**

In the prose proof of Theorem [1.1](#thm:main), the nonclassical arithmetic input is the rank-one scalar specialization (SC) of *ASHI* Theorem 8.4 (`thm:D`, `eq:Dcomparison`, with Definitions 8.1 and 8.3) and its local volume rules (*ASHI* Lemma 6.18); the optional companion sketch additionally relies on *ASHI* Sections 4–7 and 8.3–8.6 (Section 8.2 on short auxiliary rows is bypassed in rank one). The classical inputs are: (i) the grouped rational explicit formula, Riemann–von Mangoldt zero counts, and the reflected de la Vallée Poussin zero-free region feeding Section [5](#sec:carry); (ii) inertia-invariant Euler factors, Brauer induction, Hecke meromorphic continuation, completed functional equations, boundary nonvanishing on $\operatorname{Re}s=1$, unit-interval zero counts for Brauer factors, and the signed Artin explicit formula with BV mollification in Sections [6](#sec:location)–[7](#sec:poles); and (iii) Hilbert's lower ramification groups, the local Artin conductor formula, character column orthogonality, and the conductor–discriminant formula in Section [8](#sec:interval).

<a name="sec:tier1"></a>

### 9.3. Tier 1: the formal chain from the fixed comparison

Tier 1 adds 35 modules to the Stage 1–3g closure: the shared shell interface `T0`, fifteen `Stage3h` modules (rational zeta and Route A), sixteen `Stage3i` modules (profile space, comparison bundle, chain replication, finite-list and BV reductions), and the endpoint modules `T1`, `T3` and `T2`. Eight further modules, `W1`–`W8`, prove that positivity of the fixed energy on steps implies the comparison (item 5 of the theorems below). The Stage 3d–3g capstones of the preceding subsection take a shell bound or a host as a premise. Tier 1 instead derives the shell bound in Lean, and its nonclassical hypothesis is stated with the actual gamma, finite-contact and discriminant forms of a number field, with no free parameters. This subsection is the premise ledger of that chain; Section [9.4](#sec:status) records what is known about the premises.

**Profiles and fixed forms.**

Let $E/\mathbb Q$ be finite Galois with group $G_E$ and degree $e$ (`absDeg` [I1](#mod-I1)). An admissible profile (`IsAdm` [I4](#mod-I4), `Adm` [I4](#mod-I4)) is a family $u=(u_g)_{g\in G_E}$ of bounded measurable functions of the log frequency $t=\log x$ vanishing outside a common compact interval. A *step* (`IsStep` [I5](#mod-I5)) is a profile whose components are finite real combinations of indicators of half-open intervals $[a,b)$. In this variable $b(u)=\sum_g\int u_g\,dt$ is `width` [I4](#mod-I4), $r(u)=\sum_g\int u_g e^{-t}\,dt$ is `mass` [I4](#mod-I4), and $r(uv)$ is `sqForm` [I4](#mod-I4). Write

$$
P_\sigma(u;x)=\sum_g\int u_g(t-x)\,u_{\sigma g}(t)\,e^{-t}\,dt\qquad(\sigma\in G_E,\ x\ge0)
$$

for the upper-endpoint correlation (`pair` [T2](#mod-T2)). The module `T2` fixes the following forms.

1. *Gamma form* (`gammaDelay` [T2](#mod-T2), `gammaE` [T2](#mod-T2)). For a complex embedding $\iota$ of $E$ let $c_\iota\in G_E$ be the automorphism with $\iota\circ c_\iota=\overline{\iota}$, and let $\bar P(u;x)$ be the average of $P_{c_\iota}(u;x)$ over the $e$ embeddings. Then

   $$
   2A_\Gamma(u)=-(\gamma_{\mathrm E}+\log 2\pi)\,P_1(u;0)
   +\int_0^\infty\left(\frac{e^{-x}P_1(u;0)-P_1(u;x)}{1-e^{-x}}-\frac{\bar P(u;x)}{1+e^{-x}}\right)dx .
   $$

   The rational form $A_{\mathrm{real}}$ (`rationalGamma` [T2](#mod-T2)) is the same expression for one real function, with $\bar P=P_1$.

1. *Discriminant constant* $\delta_E=e^{-1}\log|\operatorname{disc}E|$ (`deltaE` [T2](#mod-T2)).

1. *Finite contact* (`lowerNumber` [T2](#mod-T2), `placeContact` [T2](#mod-T2), `finiteE` [T2](#mod-T2)). For a prime $Q\mid p$ of $E$ with inertia group $I_Q$ and $i_Q(\sigma)=\#\{n\ge0:\sigma\in G_n(Q)\}$ for the lower ramification groups,

   $$
   C_Q(u)=\frac{\log p}{|I_Q|}\Big(\sum_{j\ge1}\ \sum_{\sigma\in\operatorname{Frob}_Q^{\,j}I_Q}P_\sigma(u;j\log p)
   +\frac12\sum_{1\ne\sigma\in I_Q}i_Q(\sigma)\,P_\sigma(u;0)\Big),
   $$

   and $C(u)=\sum_p\#\{Q\mid p\}^{-1}\sum_{Q\mid p}C_Q(u)$. The Frobenius coset is the arithmetic one, and the upper label is $\sigma g$.

1. *Energy* $\mathcal W_E(u)=A_\Gamma(u)+\tfrac12\delta_E\,r(u^2)+b(u)r(u)/e-C(u)$.

These are the forms of Section [4](#sec:shell) in the log variable.

**Hypotheses.**

The chain has five hypotheses. None is constructed in Lean.

1. `SC` [T2](#mod-T2), for one field $E$. Take a finite index set $I$, a row length $m$, a leaf count $Z$, dyadic shares $c_a=2^{-k_a}$ with $k_a\ge1$ and $\sum_ac_a=1$, step leaves $d_{ia}$ with values in $\{0,1\}$, integral rows $L_i\in\mathbb Z^m$, and step outputs $Q_h$ for $h<m$. Suppose that at every slot $(g,t)$ the orders $p_i(g,t)=\#\{a:d_{ia}(g,t)=1\}$ (`slotOrder` [I1](#mod-I1)) admit an adapted row list which is echelon at every level with the level spans of the packet rows (`ScalarSlot` [G1](#mod-G1)), has unit level determinants (`UnitLevels` [G1](#mod-G1)) and leading entries $\pm1$, and that $Q_h(g,t)$ is the order of the row leading at column $h$ (`blockOrder` [G1](#mod-G1)). Then (`ScalarComparison` [G1](#mod-G1))

   $$
   \begin{aligned}
   \sum_hC(Q_h)\le{}&\sum_h\frac{b(Q_h)r(Q_h)}e+\sum_i\Big(C(p_i)-\frac{b(p_i)r(p_i)}e+\sum_a\frac{\mathcal W_E(d_{ia})}{c_a}\Big)\\
   &+\sum_{i:\,r(p_i)>0}r(p_i)\log\big(\sqrt{|I|}\,\|L_i\|\big).
   \end{aligned}
   $$

   This is the comparison of Section [4](#sec:shell) before reindexing, that is, *ASHI* (8.3) for rank-one blocks with unit metrics, identity flags and zero weights, with every term fixed.

1. `Rules` [T2](#mod-T2), for a tower $\mathbb Q\subseteq L\subseteq E$ with $L$ and $E$ Galois over $\mathbb Q$ and a cutoff $K$. Its fields say: $E$ is totally imaginary; there are symmetric bilinear forms `arch` and `contact` on admissible profiles whose diagonals on steps are $A_\Gamma$ and $C$ (`infinite_eq`, `finite_eq`); for a nonnegative step $f$ on $\operatorname{Gal}(L/\mathbb Q)$ with lift $\widehat f$ to $G_E$ one has $C(\widehat f)\ge[E:L]\,\mathcal P(F)$, where $F=e^{-t/2}f$ and $\mathcal P$ is formed with the Stage-3g Frobenius weights and cutoff $K$ (`contact_frobenius`); for nonnegative steps $u,v$ with $u_gv_g=0$, the value $|\mathtt{arch}(u,v)|$ is at most the integral of $u_g(s)v_{g'}(t)$ against `archKernel` [I1](#mod-I1) (`arch_cross`); and the contact of a common carry splits over places with weights summing to one above each prime and local different terms summing to $\delta_E$ (`contact_carry`). Two identities that earlier versions listed as fields are theorems: the gamma self-term of one marked interval, `gammaE_single_interval` [T2](#mod-T2), and the gamma form of a common carry, `gammaE_carry` [T2](#mod-T2), with their consequences for `arch`, `arch_interval_from_infinite_eq` [T2](#mod-T2) and `arch_carry_from_infinite_eq` [T2](#mod-T2). Six of the fields can be met by theorems: `exists_gamma_form` [W6](#mod-W6) and `exists_contact_form` [W7](#mod-W7) construct symmetric forms with the diagonals required by `infinite_eq` and `finite_eq`. The structure was not changed. Apart from `totally_imaginary`, its remaining fields concern values of the two forms on steps, and for symmetric bilinear forms these are determined by the diagonals on steps.

1. `FullCarry` [T2](#mod-T2). For all $A>0$ and $0<\beta\le1/8$ there are finite buckets of zeros of Mathlib's `riemannZeta` obeying the count, gap, height and spacing bounds of `Sample` [E2](#mod-E2), paired by $w=1-\bar z$, listing every zero of the open strip exactly as often as its analytic order, such that for all large $X$

   $$
   W_{\mathbb Q}(D_X)=\tfrac12\operatorname{Re}\sum_\rho H(D_X,\rho)\,H(D_X,1-\rho).
   $$

   Here $W_{\mathbb Q}$ (`ratEnergy` [I4](#mod-I4)) is formed with $A_{\mathrm{real}}$, and $D_X$ is the truncated carry of Section [5](#sec:carry) in the log variable (`carryQ` [I4](#mod-I4)). No location of zeros is assumed.

1. `ClassicalArtinMeromorphy` [H3](#mod-H3). Every nontrivial irreducible representation $\sigma$ of the Galois group of a finite Galois extension of $\mathbb Q$ has a record `ClassicalArtinData` [H3](#mod-H3): a meromorphic function with the Artin Euler product on $\operatorname{Re}s>1$, order zero on $\operatorname{Re}s\ge1$, the Frobenius trace series for its logarithmic derivative up to a function holomorphic on $\operatorname{Re}s>0$, reflection symmetry of the signed divisor in the open strip, and no poles in $\operatorname{Re}s\le0$. The record has no entireness or zero-location field.

1. `ArtinInductionToRat` [N1](#mod-N1): every Artin Euler product over a number-field base equals that of a representation of a Galois group over $\mathbb Q$ with the same invariant dimension.

The all-fields form `FixedAll` [T2](#mod-T2) says that every finite Galois $M/\mathbb Q$ has a Galois overfield $F$ and a cutoff $K$ with `SC` $F$ and an inhabitant of `Rules` $F\,M\,K$.

**Theorems.**

1. *Shell bound.* `comparison` [T2](#mod-T2) assembles `SC` $E$ and `Rules` $E\,L\,K$ into the bundle `ScalarFilteredJetComparison` [I1](#mod-I1), and `FullCarry.input` [T2](#mod-T2) gives the carry input `CarryZeroInput` [I1](#mod-I1), hence $W_{\mathbb Q}(D_X)\to0$ (`ratEnergy_tendsto_zero` [I1](#mod-I1), through `carry_self_energy_tendsto_zero` [E2](#mod-E2)). From these `finite_list_interval_bound` [I2](#mod-I2) proves the finite-list inequality [(4)](#eq:list), `backwardShellBound_of_finiteListBound` [I3](#mod-I3) carries out the BV reduction of Section 4.7, and `backwardShellBound_of_comparison` [I2](#mod-I2) concludes `BackwardShellBound` [T0](#mod-T0) for $L$: there are a cutoff and a constant $C$ such that [(1)](#eq:shell) holds for every nonnegative right-continuous profile supported in $(T-\ell_{\max},T]$ with unit-shell majorants $A_\ell$ of supremum plus variation (`ShellProfile` [T0](#mod-T0)), where $\mathcal P$ and $R$ are `primePowerCorr` [T0](#mod-T0) and `uniformBaseline` [T0](#mod-T0). This is Theorem [4.1](#thm:shell) as a Lean implication. The Lean statement is for right-continuous profiles and asserts the existence of a cutoff. Theorem [4.1](#thm:shell) for piecewise BV profiles and a prescribed cutoff $K$ follows in two steps. First replace $F_\tau(t)$ by its right limit for $t < T$ and by $0$ at $t=T$. This changes $F$ on a countable set, so $\mathcal P$ and $R$ are unchanged; the value at the right endpoint of $I_\ell$ now comes from $I_{\ell-1}$, so the new majorants are at most $2(A_\ell+A_{\ell-1})$, with $A_{-1}=0$, and the right side of [(1)](#eq:shell) grows by a constant factor. Second, if the Lean cutoff $K'$ exceeds $K$, the primes $K < p\le K'$ add at most $\|F\|_2^2\sum_{K < p\le K'}\log p/(\sqrt p-1)$ to $\mathcal P$, by the Cauchy–Schwarz inequality and a geometric series, and $\|F\|_2^2\le N\sum_\ell A_\ell^2$; if $K'\le K$, omitting primes only decreases $\mathcal P$, because every term is nonnegative.

1. *Riemann hypothesis.* `riemannHypothesis_of_shell` [H1](#mod-H1) derives Mathlib's `RiemannHypothesis` from the shell bound for $\mathbb Q$ (Sections [6](#sec:location) and [7](#sec:poles) for the trivial character). Hence `riemannHypothesis_of_comparison` [T1](#mod-T1), and the fixed form `riemannHypothesis` [T2](#mod-T2), whose type is

   $$
   \mathtt{Rules}\ E\ \mathbb Q\ K\ \to\ \mathtt{SC}\ E\ \to\ \mathtt{FullCarry}\ \to\ \mathtt{RiemannHypothesis}.
   $$

1. *Artin functions.* For a nontrivial irreducible $\sigma$ of $\operatorname{Gal}(M/\mathbb Q)$, `regularizedProduct_of_shell_routeA` [H2](#mod-H2) derives from the shell bound for $M$ and a record `ClassicalArtinData` [H3](#mod-H3) an entire function that agrees with the Euler product on $\operatorname{Re}s>1$ and whose zeros in $\operatorname{Re}s>0$ lie on the critical line (Sections [6](#sec:location) and 7.1). With inductivity this gives `regularizedArtinGRH_of_shell_routeA` [H2](#mod-H2) and `regularizedArtinHolomorphy_of_shell_routeA` [H2](#mod-H2), whose conclusions are the Stage-3g targets `RegularizedArtinGRH` [N1](#mod-N1) and `RegularizedArtinHolomorphy` [N1](#mod-N1). The fixed form is `regularizedArtin` [T2](#mod-T2), of type

   $$
   \begin{aligned}
   &\mathtt{FixedAll}\to\mathtt{FullCarry}\to\mathtt{ClassicalArtinMeromorphy}\to\mathtt{ArtinInductionToRat}\\
   &\qquad\to\mathtt{RegularizedArtinGRH}\wedge\mathtt{RegularizedArtinHolomorphy}.
   \end{aligned}
   $$

   `artinHolomorphy_of_comparison` [T1](#mod-T1) adds the unregularized statement: for a nontrivial irreducible representation over any number-field base, the Euler product is the restriction of an entire function.

1. *Indicator positivity.* `ScalarFilteredJetComparison.indicator_nonneg` [T3](#mod-T3) and `indicator_nonneg` [T2](#mod-T2): from `SC` $E$ and `Rules`, $\mathcal W_E(d)\ge0$ for every step $d$ with values in $\{0,1\}$. The proof applies the comparison to one unit row with two equal leaves of share $1/2$.

1. *Positivity implies the comparison.* Eight further modules prove Propositions [9.1](#prop:overlap) and [9.2](#prop:pos) of Section [9.4](#sec:status). `pivotOverlap` [W1](#mod-W1) and `pivotOverlap_self` [W1](#mod-W1) are the pivot overlap inequality and its case of equality, for two slot certificates of the same packet rows over an arbitrary field; `slot_overlap` [W2](#mod-W2) is the inequality for the packets and outputs of a comparison at two slots, and `normBill_nonneg` [W2](#mod-W2) gives the sign of the norm bill. The pivot overlap inequality is also proved, in both of these forms, for any finite nonempty family of slots $x_1,\dots,x_k$ (`pivotOverlap_multi` [W1](#mod-W1), `slot_overlap_multi` [W2](#mod-W2)): in the notation of Proposition [9.1](#prop:overlap), $\sum_h\prod_{r=1}^kQ_h(x_r)\ge\sum_i\prod_{r=1}^kp_i(x_r)$. The proof is that of the proposition, with one level chosen at every slot. This extension, with this argument, was proposed in a review of the first public version of this paper that was made with an AI system. The chain uses only the case of two slots. `integrableOn_delay_shiftCorr` [W5](#mod-W5) shows, through `integrableOn_delayIntegrand` [W4](#mod-W4), that the delay integrand in the gamma form of a step is integrable, and `sum_gammaE_le` [W5](#mod-W5) bounds the gamma terms of one family of steps by those of another whose products at every pair of slots it dominates, with equality at coinciding slots. `exists_gamma_form` [W6](#mod-W6) and `exists_contact_form` [W7](#mod-W7) construct symmetric bilinear forms on the admissible profiles whose diagonals are $A_\Gamma$ on steps and $C$ on all profiles, so that the fixed energy $\mathcal W_E$, in Lean `energyE` [W8](#mod-W8), is a quadratic form on steps (`exists_energy_form` [W8](#mod-W8)). `margin_eq` [W3](#mod-W3) is the algebraic identity behind Proposition [9.2](#prop:pos) for an abstract quadratic energy, and `comparison_margin_eq` [W8](#mod-W8) is the identity of that proposition for the data of `SC`, as an exact equality in which no positivity is used. The conclusion is `SC_of_energyE_nonneg` [W8](#mod-W8), whose type is

   $$
   \big(\forall u,\ \mathtt{IsStep}\ u\to0\le\mathtt{energyE}\ E\ u\big)\ \to\ \mathtt{SC}\ E
   $$

   for every number field $E$. It has no other hypothesis: $E$ need not be Galois or totally imaginary, and the proof does not use the unit level determinants or the unit pivots of the certificates. Composition with the chain gives `riemannHypothesis_of_energy_nonneg` [W8](#mod-W8), of type

   $$
   \begin{aligned}
    &\mathtt{Rules}\ E\ \mathbb Q\ K\ \to\ \big(\forall u,\ \mathtt{IsStep}\ u\to0\le\mathtt{energyE}\ E\ u\big)\\
    &\qquad\to\ \mathtt{FullCarry}\ \to\ \mathtt{RiemannHypothesis},
   \end{aligned}
   $$

   and `fixedAll_of_energy_nonneg` [W8](#mod-W8) for the all-fields form. These theorems replace the hypothesis `SC` by positivity of the Weil energy on steps. They do not prove that positivity.

**What Tier 1 does not contain.**

Tier 1 formalizes part (1) of Theorem [1.1](#thm:main) as an implication from the five hypotheses above, and the positivity modules formalize Propositions [9.1](#prop:overlap) and [9.2](#prop:pos). Proposition [9.3](#prop:explicit) is not formalized, so of the implications in Corollary [9.4](#cor:strength) Lean contains the one from (2) to (1), without hypotheses, and the one from (1) to (3) in the form of the theorems above, with the classical hypotheses as premises. Part (2), the interval inequality of Section [8](#sec:interval), and Route B of Section [7](#sec:poles) are not part of it. The classical hypotheses are assumed, not derived from Mathlib: neither the local rules, nor the explicit formula, nor the Artin records are constructed for any field. The archive statement of Artin holomorphy ([1](#bib-alpoge)) was compared with `artinHolomorphy_of_comparison` [T1](#mod-T1) in a separate file that is not part of this library. Finally, only the instances through `T2` carry arithmetic meaning. The abstract bundle `ScalarFilteredJetComparison` [I1](#mod-I1) leaves `arch`, `contact` and `delta` free, and its fields are stable under the shift $\delta\mapsto\delta+2\tau$, $\mathtt{contact}\mapsto\mathtt{contact}+\tau\,r(uv)$ with $\tau\ge0$, so the bundle does not determine $\delta$; likewise `CarryZeroInput` [I1](#mod-I1) with a free gamma functional can be met without any zeros. The fixed forms and the multiplicity clause of `FullCarry` remove both freedoms.

<a name="sec:status"></a>

### 9.4. Mathematical status of the Tier 1 hypotheses

The five hypotheses of Section [9.3](#sec:tier1) do not have equal standing. Four are classical theorems written as Lean hypotheses. The fifth, `SC`, is exactly as strong as the conclusion drawn from it. Two kinds of written argument lead to it, and neither is verified here. The first is the theory of *ASHI*: `SC` is a special case of a theorem stated there (Theorem 8.4), and of the generalization of that theorem to blocks with arbitrary semistable filtrations, of which blocks of rank one are a trivial case, that Chen ([15](#bib-chenrank), Theorem 9.1) derives along the lines of the proof in *ASHI* from the product formula, the arithmetic jet rules and the calibration theorems of *ASHI* Sections 5–7. The second runs in the converse direction: by Corollary [9.4](#cor:strength), `SC` follows from the Riemann hypothesis together with holomorphy and GRH for the Artin $L$-functions of the field, and the archive ([1](#bib-alpoge)) contains statements of this kind (`ExtendedRiemannHypothesis`, `ArtinHolomorphy`) whose proofs Lean accepts according to the checks cited in Section [1](#sec:intro). Those statements are the conclusions of the present chain, so the second argument cannot be used to prove them through the chain. We know of no proof of `SC` that uses neither results of *ASHI* nor a statement of the strength of its conclusion. This subsection records the evidence, with sketches for the classical statements, and proves the two statements that make the first assertion precise. These two, Propositions [9.1](#prop:overlap) and [9.2](#prop:pos), are also proved in Lean (item 5 of the theorems of Section [9.3](#sec:tier1)), and they and Corollary [9.4](#cor:strength) are in substance contained in Chen ([14](#bib-chenequiv)), as explained in Section [1](#sec:intro). Nothing else here is formalized except where a Lean declaration is cited.

**The classical hypotheses.**

*Local rules.* `Rules` $E\,L\,K$ holds for every totally imaginary Galois $E$, every Galois subfield $L$ and every cutoff $K$. On steps, $A_\Gamma$ and $C$ are quadratic forms given by convergent integrals and finite sums: $P_1(u;x)-P_1(u;0)=O_u(x)$ as $x\to0$ for a step $u$, all correlations vanish once $x$ exceeds the length of the support, only finitely many prime powers lie below the support ratio, and only finitely many primes ramify. Polarization gives symmetric bilinear forms on the space of steps, and composing with a linear projection of the admissible profiles onto the steps extends them. The Frobenius inequality is the computation of Section [4](#sec:shell): the automorphisms allowed at delay $j\log p$ form the coset $\operatorname{Frob}_Q^{\,j}I_Q$, restriction to $L$ kills inertia when $p$ is unramified in $L$, the factor $|I_Q|$ cancels, and every remaining contact of a nonnegative profile is nonnegative; at primes ramified in $L$ the Stage-3g weight is zero. The inequality therefore holds for every $K$. A cutoff beyond the ramification of $L$ is needed only for the weights to sum to one, and `backwardShellBound_of_comparison` [I2](#mod-I2) raises the cutoff for that purpose. The carry decomposition is Hilbert's formula $d_Q=\sum_{n\ge0}(|G_n(Q)|-1)$ for the different exponent ([9](#bib-serre)), which gives $\sum_{1\ne\sigma\in I_Q}i_Q(\sigma)=d_Q$, together with $\sum_Qn_Q\delta_Q=\delta_E$ ([8](#bib-neukirch)). The cross bound has slack. Polarizing $A_\Gamma$ for nonnegative steps $u,v$ with $u_gv_g=0$ gives exactly

$$
\big\lvert\mathtt{arch}(u,v)\big\rvert=\frac14\sum_g\iint\frac{u_g(s)v_g(t)}{|e^s-e^t|}\,ds\,dt
+\frac14\operatorname{avg}_\iota\sum_g\iint\frac{u_g(s)v_{c_\iota g}(t)}{e^s+e^t}\,ds\,dt ,
$$

whereas `archKernel` [I1](#mod-I1) has the constant $1/2$ and puts the sum kernel on every pair of labels.

*Explicit formula.* `FullCarry` is the Weil explicit formula ([11](#bib-weil), [12](#bib-bombieri)) for $\zeta$ and the test $\Phi(s)=H(D_X,s)H(D_X,1-s)=\int P(x)e^{sx}\,dx$, where $P$ is the correlation of $D_X$. Integrate $(\Lambda'/\Lambda)\Phi$ over the boundary of $-1\le\operatorname{Re}s\le2$, with $\Lambda(s)=\Gamma_{\mathbb R}(s)\zeta(s)$ and $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$. The Euler series gives $-\sum_pC_p^0(D_X)$. The identity

$$
2\,\frac{\Gamma_{\mathbb R}'}{\Gamma_{\mathbb R}}(s)=-\gamma_{\mathrm E}-\log2\pi
+\int_0^\infty\frac{e^{-x}-e^{-sx}}{1-e^{-x}}\,dx-\int_0^\infty\frac{e^{-sx}}{1+e^{-x}}\,dx
\qquad(\operatorname{Re}s>0),
$$

which follows from Gauss's integral for the digamma function and the duplication formula, gives $A_{\mathrm{real}}(D_X)$ with its factor $1/2$. The poles of $\Lambda$ at $0$ and $1$ give the baseline $b_{\mathbb Q}r_{\mathbb Q}=H(D_X,0)H(D_X,1)$, and the zeros give $\sum_\rho\Phi(\rho)$ with multiplicity. No location of the zeros enters: for a zero off the line the term is a product of two different values of $H$, not a square. For the horizontal segments take heights $T\to\infty$ whose distance from every ordinate of a zero is $\gg1/\log T$; the unit-interval zero count provides them, as in the selection of heights in Section 7.2. On these segments $\Lambda'/\Lambda=O(\log^2T)$, while $H(D_X,s)=O_X((1+|\operatorname{Im}s|)^{-1})$ in the strip gives $\Phi=O_X(T^{-2})$, so their contribution tends to zero. The same decay and the zero count make the sum over zeros absolutely convergent. The buckets $16^k\le|\operatorname{Im}\rho|<16^{k+1}$ and their reflections satisfy `Sample` [E2](#mod-E2) by the Riemann–von Mangoldt count and the classical zero-free region ([10](#bib-ik)). This is the input of Section [5](#sec:carry), written there in the frequency variable.

*Artin inputs.* `ClassicalArtinMeromorphy` [H3](#mod-H3) is Brauer's theorem with Hecke's functional equation and boundary nonvanishing; the record does not assert entireness. `ArtinInductionToRat` [N1](#mod-N1) is invariance of Artin $L$-functions under inflation and induction, with the ramified Euler factors ([8](#bib-neukirch), Chapter VII, Sections 10–12).

**The comparison is equivalent to positivity.**

Fix the data of `SC`: packet rows $L_i\in\mathbb Q^m$ and, at each slot $x=(g,t)$, orders $p_i(x)$ with a slot certificate and outputs $Q_h(x)$. Propositions [9.1](#prop:overlap) and [9.2](#prop:pos) are theorems of the Lean project (`pivotOverlap` [W1](#mod-W1), `pivotOverlap_self` [W1](#mod-W1), `comparison_margin_eq` [W8](#mod-W8), `SC_of_energyE_nonneg` [W8](#mod-W8)), where they hold for every number field, and they are in substance special cases of Theorem 9.1 of Chen ([14](#bib-chenequiv)) and of the argument in its proof. The proofs are short and are given here for the reader.

<a name="prop:overlap"></a>

**Proposition 9.1 (Pivot overlap).**

For any two slots $x,y$,

$$
\sum_hQ_h(x)Q_h(y)\ \ge\ \sum_ip_i(x)p_i(y),
$$

with equality when $x=y$.

*Proof.*

For a subspace $V\subseteq\mathbb Q^m$ let $J(V)$ be the set of columns $h$ such that some vector of $V$ has its last nonzero coordinate at $h$. If $H_h$ denotes the vectors supported on the first $h$ columns, then $h\in J(V)$ exactly when $\dim(V\cap H_{h+1})-\dim(V\cap H_h)=1$, so $|J(V)|=\dim V$ by telescoping; and $V\subseteq V'$ implies $J(V)\subseteq J(V')$. Let $V_j(x)$ be the span of the packet rows with $p_i(x)\ge j$. The certificate provides an echelon basis of $V_j(x)$ whose leading columns are distinct, so $J(V_j(x))$ is the set of those leading columns and $Q_h(x)=\#\{j\ge1:h\in J(V_j(x))\}$ (`ScalarSlot.dprefix` [G1](#mod-G1)). Hence

$$
\sum_hQ_h(x)Q_h(y)=\sum_{j,k\ge1}\big|J(V_j(x))\cap J(V_k(y))\big| .
$$

For fixed $j,k$ the packet rows with $p_i(x)\ge j$ and $p_i(y)\ge k$ are independent, since the rows active at $x$ at level $j$ are. Their span $U$ lies in $V_j(x)\cap V_k(y)$, so $J(U)\subseteq J(V_j(x))\cap J(V_k(y))$ and the intersection has at least $\dim U=\#\{i:p_i(x)\ge j,\ p_i(y)\ge k\}$ elements. Summing over $j,k$ gives $\sum_ip_i(x)p_i(y)$. At $x=y$ the positive values of $Q_h(x)$ are a relabelling of the positive values of $p_i(x)$.
$\square$

<a name="prop:pos"></a>

**Proposition 9.2 (Positivity on steps implies the comparison).**

Let $E/\mathbb Q$ be finite Galois and let $M$ be the right side minus the left side of the inequality in `SC`, for data as above. Then

$$
M=\sum_h\mathcal W_E(Q_h)+\sum_{i,a}c_a\,\mathcal W_E\big(d_{ia}/c_a-p_i\big)
+\Big(\sum_iA_\Gamma(p_i)-\sum_hA_\Gamma(Q_h)\Big)+\mathcal N ,
$$

where $\mathcal N$ is the norm bill. The last two terms are nonnegative. In particular, if $\mathcal W_E(u)\ge0$ for every real step $u$, then `SC` $E$ holds.

*Proof.*

Substitute $b\,r/e-C=\mathcal W_E-A_\Gamma-\tfrac12\delta_Er(u^2)$ for the outputs and for the packets. By Proposition [9.1](#prop:overlap) at $x=y$ we have $\sum_hr(Q_h^2)=\sum_ir(p_i^2)$, so the discriminant terms cancel. Since $\mathcal W_E$ is a quadratic form on steps, $\sum_ac_a=1$ and $\sum_ad_{ia}=p_i$, we have $\sum_a\mathcal W_E(d_{ia})/c_a-\mathcal W_E(p_i)=\sum_ac_a\mathcal W_E(d_{ia}/c_a-p_i)$. This gives the identity. For the gamma terms apply Proposition [9.1](#prop:overlap) to the slots $(g,t-x)$ and $(\sigma g,t)$ and integrate: $\sum_hP_\sigma(Q_h;x)\ge\sum_iP_\sigma(p_i;x)$ for all $\sigma$ and $x\ge0$, with equality for $\sigma=1$, $x=0$. In $2A_\Gamma$ the values $P_1(\cdot\,;0)$ therefore cancel between the two sums, and the remaining correlations enter with the negative weights $-1/(1-e^{-x})$ and $-1/(1+e^{-x})$. Finally $\mathcal N\ge0$: a packet of positive mass is active at some slot, so its row is nonzero by independence, and a nonzero integral row has norm at least $1$.
$\square$

<a name="prop:explicit"></a>

**Proposition 9.3 (Explicit formula for the fixed energy).**

Let $E$ be a totally imaginary Galois field and $u$ a real step. Let $\lambda$ be the left regular representation of $G_E$, $(\lambda_af)(g)=f(a^{-1}g)$, and for an irreducible character $\chi$ of degree $d_\chi$ let $\Pi_\chi=(d_\chi/e)\sum_h\overline{\chi(h)}\lambda_h$ be its isotypic projector. With the column $H(s)=\big(\int u_g(t)e^{-st}\,dt\big)_g$ put $X_\chi(s)=H(1-s)^{\mathsf T}\Pi_\chi H(s)$. With this convention $H(1-s)^{\mathsf T}\lambda_aH(s)=\sum_gH_{ag}(1-s)H_g(s)=\int_{\mathbb R}P_a(u;x)e^{sx}\,dx$, where the formula for $P_a(u;x)$ is used for all real $x$: the translated label is on the upper slot, as in Section [9.3](#sec:tier1). Then

$$
\mathcal W_E(u)=\frac12\sum_\chi\frac1{d_\chi}\sum_\rho\operatorname{ord}_\rho L(\cdot,\chi)\,X_\chi(\rho),
$$

where $\rho$ runs over the divisor of $L(s,\chi)$ in $0<\operatorname{Re}s<1$, poles counted with negative order, and $L(s,\mathbf 1)=\zeta(s)$. On $\operatorname{Re}s=1/2$ one has $X_\chi(s)=\|\Pi_\chi H(s)\|^2\ge0$.

*Sketch of proof.*

Repeat the contour argument for `FullCarry` with the completed functions $\Lambda(s,\chi)$ and the tests $X_\chi/d_\chi$, and sum over $\chi$. The functional equation exchanges $\chi$ and $\bar\chi$, and $X_\chi(1-s)=X_{\bar\chi}(s)$. Four identifications fix the normalization. First, the operator $\sum_{Q\mid p}n_Q\operatorname{avg}_{a\in\operatorname{Frob}_Q^jI_Q}\lambda_a$ is central and acts on the $\chi$-isotypic part by $\operatorname{tr}(\operatorname{Frob}_Q^j\mid V_\chi^{I_Q})/d_\chi$, so the Euler series give the unequal-level part of $C$. Second, the local conductor exponent is $|I_Q|^{-1}\big(d_\chi d_Q-\sum_{1\ne a\in I_Q}i_Q(a)\chi(a)\big)$ ([9](#bib-serre)), so the conductor terms give $\tfrac12\delta_Er(u^2)$ minus the equal-level part of $C$. Third, $\Lambda(s,\chi)$ has $(d_\chi+\chi(c))/2$ factors $\Gamma_{\mathbb R}(s)$ and $(d_\chi-\chi(c))/2$ factors $\Gamma_{\mathbb R}(s+1)$; their digamma integrals differ only in the sign of the sum kernel, which gives $A_\Gamma$. Fourth, $\Pi_{\mathbf 1}$ has all entries $1/e$, so the two poles of $\Lambda(s,\mathbf 1)$ give $b(u)r(u)/e$. For $u$ real and $\operatorname{Re}s=1/2$ we have $H(1-s)=\overline{H(s)}$, and $\Pi_\chi$ is an orthogonal projector.
$\square$

For a common lift $u=\widehat D$ only $\chi=\mathbf 1$ contributes and the formula reduces to $\mathcal W_E(\widehat D)=e\,W_{\mathbb Q}(D)$ with the right side of `FullCarry`. We give only a sketch of Proposition [9.3](#prop:explicit); its normalization was confirmed numerically for $E=\mathbb Q(i)$ (see the diagnostics below). When all zeros and poles in the open strip lie on the critical line, which is the case used in Corollary [9.4](#cor:strength), a detailed proof is given by Chen ([14](#bib-chenequiv), Proposition 2.3 and Theorem 2.1).

<a name="cor:strength"></a>

**Corollary 9.4 (Strength of the comparison).**

Let $E$ be a totally imaginary Galois field. Given the classical hypotheses for $E$ and its Galois subfields, the following are equivalent.

1. `SC` $E$.

1. $\mathcal W_E(u)\ge0$ for every real step $u$.

1. For every nontrivial irreducible character $\chi$ of $G_E$ the function $L(s,\chi)$ is entire, and all zeros of these functions and of $\zeta$ in the open strip lie on $\operatorname{Re}s=1/2$.

*Proof.*

(2) implies (1) by Proposition [9.2](#prop:pos) (in Lean, `SC_of_energyE_nonneg` [W8](#mod-W8)). (3) implies (2) by Proposition [9.3](#prop:explicit): all orders are nonnegative and all $X_\chi(\rho)$ are nonnegative. (1) implies (3) by the Lean theorems of Section [9.3](#sec:tier1): `riemannHypothesis` [T2](#mod-T2) gives the statement for $\zeta$, and `comparison` [T2](#mod-T2) with $L=E$, `backwardShellBound_of_comparison` [I2](#mod-I2) and `regularizedProduct_of_shell_routeA` [H2](#mod-H2) give, for each nontrivial irreducible $\sigma$ of $G_E$, an entire function with the Euler product of $L(s,\sigma)$ and zeros on the critical line. An equivalence of the same kind is ([14](#bib-chenequiv), Theorem 1.1), where the comparison is taken either with all permitted packet rows, filtrations, metrics and frame weights or restricted to a family with three packets per cell.
$\square$

<a name="rem:tier1"></a>

**Remark 9.5 (Reading of Tier 1).**

By Corollary [9.4](#cor:strength), the hypothesis `SC` for $E=\mathbb Q(i)$ is equivalent to the Riemann hypothesis together with GRH for the Dirichlet $L$-function of conductor $4$, and `FixedAll` [T2](#mod-T2) is equivalent to holomorphy and GRH for all Artin $L$-functions over $\mathbb Q$. Tier 1 therefore does not reduce the Riemann hypothesis to a weaker statement. What it establishes is that the passage from the comparison to the shell bound, to the location of zeros and to the exclusion of poles is correct as a formal implication, and that the comparison can be stated without free parameters. For a general field, GRH for $\zeta_E$ alone is not condition (3): it places the signed divisors of the Artin factors on the line, but it is not known to exclude poles there.

**The comparison without its norm term.**

Call *reduced comparison* the statement obtained from `SC` by deleting the last sum of its inequality, the sum of the terms $r(p_i)\log(\sqrt{|I|}\,\|L_i\|)$. For every number field $E$ the reduced comparison is equivalent to `SC` $E$. The deleted sum is nonnegative, since a packet of positive mass has a nonzero integral row, whose norm is at least one; so the reduced comparison implies `SC`. Conversely, take data as in `SC`, let $N$ be the deleted sum and let $M_0$ be the right side of the inequality without $N$, minus the left side. For $D=2^b$ replace every leaf by $D$ copies of itself, each with the share $c_a/D$, and keep the rows. The shares are again negative powers of two with sum one. At every slot all orders are multiplied by $D$, so the packets whose order exceeds a level $j$ are those whose former order exceeds $\lfloor j/D\rfloor$: the conditions on the adapted row list at level $j$ are the former conditions at level $\lfloor j/D\rfloor$, with the same rows and leading columns, and the outputs are $DQ_h$. The forms $C$ and $b\cdot r$ are quadratic, and $\sum_a D\cdot\mathcal W_E(d_{ia})/(c_a/D)=D^2\sum_a\mathcal W_E(d_{ia})/c_a$, so that $M_0$ is multiplied by $D^2$; the sum $N$, in which the rows and $|I|$ are unchanged and the masses are multiplied by $D$, is multiplied by $D$. Thus `SC` gives $0\le D^2M_0+DN$ for every $b$, and $M_0\ge0$ follows on dividing by $D^2$ and letting $b$ tend to infinity. In particular a presentation with $M_0<0$ yields one that violates `SC` itself, by replication with $D>N/(-M_0)$. This observation was made in a review of a draft of this paper that was made with an AI system; an AI system used for this project checked the argument against the definition `SC` [T2](#mod-T2). It is not formalized.

**Relation to ASHI.**

Under the dictionary of Section [4](#sec:shell) (blocks of rank one, coordinate metrics, identity flags, zero weights, integral rational rows, unit pivots, unit level determinants, half-open step endpoints), *ASHI* Theorem 8.4 as printed has `SC` $E$ as a special case for every totally imaginary Galois $E$. Each term of *ASHI* (8.3) matches the corresponding term of `ScalarComparison` [G1](#mod-G1), including the factor $1/e$ in the baseline, the normalization $\nu_v(p)=\log p$, the factor $1/2$ for the two orientations of an equal-level pair, and natural logarithms in the norm bill. This is a comparison of statements. We have not verified the proof of *ASHI* Theorem 8.4, nor the adelic and Fontaine-jet constructions of *ASHI* Sections 4–7 on which it rests. The Lean release that accompanies that preprint does not cover its main results, by its own scope statement ([2](#bib-ashi)). For this project an AI system read the proof once, in the case of blocks of rank one over $\mathbb Q(i)$ (*ASHI* Sections 4–8). The system reported that it found no incorrect step. That report is an informal evaluation and not a verification: no step was formalized, and a second pass, also by an AI system, checked only the passages cited in this paragraph against the source. The reading does show where a verification would have to be made. By the introduction of *ASHI*, the proof uses the simultaneous adelic comparison ([4](#bib-simultaneous), Theorem 1.3), based on ([3](#bib-adelic), Theorem A.1), and the product formula for windows ([20](#bib-windows), Theorem 6.6). According to the reading, and apart from the product formula for scalars, *ASHI* Sections 5–8 compare the finite places with the infinite places only through instances of that product formula, which is quoted as *ASHI* Eq. (5.1). Its form for windows on conjugate signals (*ASHI* Theorem 5.1) is derived in *ASHI* Section 5 with the height inequality ([4](#bib-simultaneous), Theorem 2.11), and the proof of *ASHI* Proposition 8.8 applies it with all places at once. No statement about zeros of $L$-functions occurs in *ASHI* Sections 5–8, and the only result on the distribution of primes cited there is the Chebotarev density theorem with the error term of Lagarias and Odlyzko. On this reading, the inequality that Corollary [9.4](#cor:strength) shows to have the strength of GRH enters with the cited results of the companion preprints and is carried to the comparison by the jet rules and the calibration of *ASHI* Sections 6–7. The reading covered these two sections once and the companion preprints only in small part; the definitions of the test values were not checked.

At the root of this chain, the adelic comparison ([3](#bib-adelic), Theorem A.1), a machine check of a related statement is available. OpenAI's Lean library at the same commit contains, among the theorems on which its proof of the extended Riemann hypothesis for Dedekind zeta functions ([5](#bib-erh)) depends, the theorem `OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.exists_pf`, which the comments in the library describe as a strengthened finite form of ([5](#bib-erh), Theorem 4.2). It asserts that there is one price $H$ on placed tensors over $\overline{\mathbb Q}$ such that, for every number field $F$, every nonzero placed tensor $T$ over $F$ with integral entries, every finite set $S$ of finite places of $F$ and every $t>0$, there are local prices $P_v$ ($v\in S$), bounded by $H$ on locally integral tensors, with

$$
\sum_{v\in S}n_v\bigl(H(T)-P_v(T)\bigr)\le t\sum_{v\mid\infty}n_v\log\lVert T\rVert_v,
$$

where $n_v$ is the local degree at $v$ divided by $[F:\mathbb Q]$ and $\lVert T\rVert_v$ is the Euclidean norm of the entries at $v$. The prices $P_v$ may depend on $T$, $S$ and $t$. For this project we compiled the 1,081 modules of the library on which this theorem and its theorems on the Riemann hypothesis, on primitive Dirichlet characters and on Dedekind zeta functions depend, with the Lean version and the Mathlib revision that the library pins, and replayed these modules in the Lean kernel with the driver of this release (37,485 constants). By Lean's report, the theorem depends on the axioms `propext`, `Classical.choice` and `Quot.sound` only, and so do those three theorems. The record is in `audits/openai_erh_closure/`. This is a check of Lean theorems as that library states them. Whether its definitions of prices express the tensor functionals of the preprints is a separate question, to which we return below, and we did not run OpenAI's own comparison tool. An independent check of the library's proof of the extended Riemann hypothesis by M. O. Rubinstein ([26](#bib-rubinsteincheck)), completed on 12 December 2026 and so before ours, did run it. On an earlier commit of the repository, that check reports that the 1,083 modules of the proof compile, that a replay through the Lean kernel accepts every one of them, that OpenAI's comparison tool accepts the proofs for both of the library's statement files for this family, and that five further checkers accept the exported proof. Those 1,083 modules are the 1,081 of our record together with the two statement files, and the SHA-256 digests that the check publishes for its 1,083 source files agree with the digests of the same files at the commit that we used, so that the two checks concern the same source text. For this revision an AI system read the report of that check and compared its list of modules and its digests with ours; the check itself was not repeated or examined. In addition, another AI system read the proof of ([3](#bib-adelic), Theorem A.1) in the preprint once and reported no refutation and no definite gap; that report, too, is an informal evaluation and not a verification.

The Lean theorem is not yet the statement that *ASHI* uses: ([4](#bib-simultaneous), Theorem 1.3) requires, at each prime, one probability law on local functionals that serves all tensors and all scales, whereas in the Lean theorem the local prices are chosen after the tensor. For this project an AI system wrote out a proof that the Lean theorem implies ([4](#bib-simultaneous), Theorem 1.3), and a second AI system checked that proof step by step; Appendix [B](#sec:bridge) gives it. The Lean theorem, applied to tensor products of finitely many test tensors, gives the inequality for every combination of the tests with nonnegative integer coefficients; a separation argument in finite dimension and the compactness of the space of local functionals then give the laws. The first step is a Lean theorem proved against that library (`audits/openai_erh_closure/ProductTest.lean`); the rest is a written proof and is not formalized. It depends on a dictionary between the Lean definitions and those of ([4](#bib-simultaneous), Section 1), which is not formalized either: the first system wrote the dictionary and reported that the definitions agree, with the same normalizations, and the second compared the main definitions with that section and found the same. The same two systems read the proof of the height inequality ([4](#bib-simultaneous), Theorem 2.11): the first read all of it and its use in *ASHI* Lemma 5.9 once and reported no gap; the second read the simultaneous approximation lemma and the proof of the theorem and found none, and did not read the convexity lemma and the Gauss extension on which that proof depends. These reports are informal evaluations and not verifications.

The next result in the chain is the product formula for windows ([20](#bib-windows), Theorem 6.6). For this project an AI system read its proof once ([20](#bib-windows), Section 6), together with the results of ([4](#bib-simultaneous)) that it identified as inputs of that proof, taking ([4](#bib-simultaneous), Theorems 1.3 and 2.11) as given. The system reported that it located no gap; by its own statement of coverage it did not follow every result cited inside those inputs. According to its report, the adelic inequality enters the proof through the empirical height bound ([20](#bib-windows), Lemma 6.12), which applies a special case of ([4](#bib-simultaneous), Theorem 2.11), and the step that most needs a second reading is the power penalty estimate ([20](#bib-windows), Lemma 6.14). A second AI system checked parts of the report against the source: the statement of the theorem, the passage that defines the mean at positive scale and bounds the values to be averaged, given the lid sensor formula ([20](#bib-windows), Lemma 6.11), and the constant in one of the two archimedean corrections of the theorem, which it recomputed from the end of the proof. It also tested numerically, for bounds up to $10^6$, two inequalities for sums over primes that the report derives from the theorem over $\mathbb Q$, and found that they hold; it did not check their derivation, and it did not read the proofs of the three lemmas. The power penalty estimate has since had a second reading, made by the same AI model in a separate session that was given the statement of the theorem and not the first reading of the proof. It read ([20](#bib-windows), Lemma 6.14) and the determinant bound which that lemma uses ([4](#bib-simultaneous), Lemma 13.4), and reported no gap. The lemma bounds a loss by an expectation over an exponential law, and the constant $1-\gamma$ in the theorem comes from that law, so the session also tested the law. For one family of penalty profiles it proved, without the determinant bound, a lower bound for the loss; the exponential law is consistent with that bound, and a second law with the same mean, which we had proposed as a rival, is not. From the theorem and from local rules of ([4](#bib-simultaneous)) that it took on trust, it derived inequalities between explicit numbers that hold with the printed constant and would fail if $1-\gamma$ were replaced by zero. These tests bound the constant from below only. The second AI system checked this reading in part as well: it repeated the computations, recomputed two of the examples by hand, and tested one inequality from the proof of the determinant bound on random matrices; it did not check the reconstruction of the two proofs or the derivation of those inequalities. These reports, too, are informal evaluations and not verifications.

*ASHI* uses more than ([20](#bib-windows), Theorem 6.6): the extension of that theorem to exact angular taps ([20](#bib-windows), Proposition 7.6), and the form for windows on conjugate signals, *ASHI* Theorem 5.1. The model that read the proof of ([20](#bib-windows), Theorem 6.6) read the proofs of both once, in a new session, namely ([20](#bib-windows), Section 7) and *ASHI* Section 5; it took ([20](#bib-windows), Theorem 6.6) and the lemmas of ([20](#bib-windows), Section 6) as given, and reported no gap. According to its report, exact taps are brought under the theorem by uniform approximation at a fixed modulus ([20](#bib-windows), Lemma 7.5); in *ASHI* Theorem 5.1 the terms for pairs of windows come from a statement of linear algebra about pivots (*ASHI* Lemma 5.11), and the adelic inequality enters through *ASHI* Lemma 5.9, which applies ([4](#bib-simultaneous), Theorem 2.11). The report also says that one passage in the proof of *ASHI* Proposition 5.4 has to be read as choosing a new auxiliary limit system, since the system chosen in ([20](#bib-windows)) cannot be extended, and that this reading suffices. It derived inequalities for sums over primes from the theorem for $\mathbb Q(i)$ and tested them numerically; all of them hold. The second AI system tested *ASHI* Lemma 5.11 numerically on random configurations, recomputed the numerical constant in the statement of the theorem and its example with one window, read ([20](#bib-windows), Proposition 7.6) with its proof, and repeated the computations for the sums over primes; it did not check ([20](#bib-windows), Lemma 7.5), the other lemmas of *ASHI* Section 5, or the derivation of those inequalities. These reports are informal evaluations as well.

*ASHI* Section 6 evaluates the finite-place side of the comparison: it computes the capacities of the local readings from lengths of modules over Witt rings, and the prime-power terms of the final inequality come from its count of contacts. The same model read this section once, in a new session, and reported no gap inside the section. This verdict is conditional. According to the report, the algebra of the section (lengths, contacts between slots, the pivot and determinant rules for local volumes) does not depend on other results, but every statement that turns a length into a capacity, beginning with *ASHI* Lemma 6.4, rests on results which the section takes from ([20](#bib-windows), Section 8) and from the calculus of readings in ([4](#bib-simultaneous), Sections 4, 5 and 10). The session read the proofs of three of those results once. The second AI system repeated the computations of the report. With a program of its own it checked, for nine step profiles over $\mathbb Q(i)$ that involve split, inert and ramified primes, that the contact count of *ASHI* Section 6, summed over the places, agrees to forty digits with the finite contact form of our statement (`finiteE` [T2](#mod-T2)), and, in ten cases with one input, that the length which the section computes equals that count. It read the proofs of *ASHI* Lemma 6.4 and Theorem 6.21 and agrees in outline with the account which the report gives of them, on the same condition; it did not check the reconstructions of the other proofs in the report, its list of the results taken from elsewhere, or its reading of their proofs. This report is an informal evaluation as well.

The results which *ASHI* Section 6 takes from the two companion preprints have since had a reading of their own, by the same model in a new session; the session was given the verdict of the reading of Section 6 and its list of those results, and not its account of their proofs. It read the lemma on weighted profiles and literal saturation ([20](#bib-windows), Lemmas 8.19 and 8.20), residue saturation and the descent of readings along a surjection ([4](#bib-simultaneous), Theorem 10.6 and Lemma 10.8), and the lattice, transfer and interval rules of the calculus of readings with their passage to the limit ([4](#bib-simultaneous), Section 4, from Definition 4.8, and Proposition 5.11). It reported no gap in these results as stated, and that they give *ASHI* Lemma 6.4 the equalities which that lemma needs, each proved in both directions. This verdict is conditional, too. According to the report, the normalization of every capacity goes back to the formula for the capacity of a query on a sector ([4](#bib-simultaneous), Theorem 7.12), whose proof the session read only in part (a later reading of that proof is described below); and the tests which the session made, of identities for Witt vectors and of the rules in an exact model on finite abelian groups, do not compute a capacity of the functionals themselves. By reading the source of OpenAI's library, the session found there formal counterparts of an earlier form of this calculus, for prime fields, which belongs to the library's proof of the extended Riemann hypothesis, and no counterpart of the results named in this paragraph. The second AI system repeated the computations of the report and checked the identities for Witt vectors in nine cases with a program of its own. One of the three programs of the report gives the output of the report with the version of the SymPy library that the session used (1.14) and stops with an earlier one (1.12); the second AI system traced the difference to the library, at a step at which the identity under test is $\pi\cdot(-2)=-2\pi$. It read the proofs of ([4](#bib-simultaneous), Propositions 4.22 and 4.27, Lemmas 4.28 and 10.8), of the second part of ([4](#bib-simultaneous), Theorem 10.6) and of ([20](#bib-windows), Lemma 8.20), and found no error in them, given the results which they cite. It had Lean print ten of the declarations of the library that the report names, against the build described above; each of them depends only on the three axioms named above. It did not check the proof of ([20](#bib-windows), Lemma 8.19), the first part of ([4](#bib-simultaneous), Theorem 10.6), the proof of ([4](#bib-simultaneous), Theorem 7.12), or the statement that the library has no counterpart of the results named here. This report is an informal evaluation as well.

*ASHI* Section 7 proves the calibration theorem (*ASHI* Theorem 7.4). For every sufficiently large value of a parameter $G$ it constructs a system of auxiliary values, built from trees of multiplication gates, for the tests to which Section 8 applies Eq. (5.1), and it determines the costs of the readings involved up to errors that tend to zero as $G$ grows. The same model read this section once, in a new session that had the first reading without its notes on this section, and took as given the results discussed in the preceding paragraphs, up to those of *ASHI* Section 6. It reported that it located no gap that defeats the theorem. This verdict is conditional as well: the section takes further results from ([20](#bib-windows), Sections 10–13) and ([4](#bib-simultaneous), Sections 3–6 and 10), and, apart from those named in the preceding paragraph and the one discussed in the next, these have had no reading of their own. According to the report, the equalities of the theorem are obtained from two opposite inequalities and not from an upper bound alone, and they hold for averages over an auxiliary parameter, which is how Section 8 uses them; Eq. (5.1) is used three times in the section, each time at a single finite place; and the only input on the distribution of primes is the Chebotarev density theorem with the error term of Lagarias and Odlyzko ([20](#bib-windows), Lemma 9.6), which is unconditional. The report named, as the input that most needed a reading of its own, the lower bound for the cost of reading a convolution of new inputs ([20](#bib-windows), Lemma 11.5), on which, by the report, four of the five parts of the theorem depend; the next paragraph describes that reading. The second AI system repeated the computations of the report. With a program of its own it tested the linear algebra of *ASHI* Lemma 7.22 on random cases over four finite fields, the count of lattice points behind the constant of *ASHI* Lemma 7.5, and the approximation of *ASHI* Lemma 7.23. It followed by hand the proofs of *ASHI* Lemmas 7.5, 7.22 and 7.23 and of Proposition 7.18, and the selection step of Lemma 7.19, and found no error in them, given the results which they cite. It did not check the arguments about costs in the rest of the section, most of the relations between the parameters, the list of results taken from elsewhere, or the fit of the theorem with its uses in Section 8. This report is an informal evaluation as well.

That lower bound concerns the $2K-1$ coefficients of the product of two polynomials whose $2K$ coefficients are new inputs in a finite field: reading all of them costs at least $2K-\sqrt{2K}$ times what reading one new element of the field costs, up to a factor close to one ([20](#bib-windows), Lemma 11.5). The same model read the lemma and the two lemmas on which it rests ([20](#bib-windows), Lemmas 11.3 and 11.4) once, in a new session; these proofs had had no reading before. It reported that the first, a statement of algebra, holds over the integers, and that it found no gap in the other two. This verdict is conditional: the proofs adapt an argument of ([4](#bib-simultaneous), Section 12), which the session also read once, and they use results of ([4](#bib-simultaneous), Sections 8–10 and 13), of which the report names one whose proof it did not read ([4](#bib-simultaneous), Theorem 8.2) as the most important; a later reading of that theorem is described below. According to the report, the bound is proved for the whole list of coefficients at once and not for one coefficient at a time, and it is an exact inequality for each fixed choice of the parameters after the limits that define the costs, so that it may be applied with parameters that grow afterwards, as *ASHI* Section 7 does. We had put one objection to the session: for a single product of two new inputs the argument gives the full cost of one new element of the field, although the product of two independent uniform elements is not uniformly distributed. The report answers that the upper bound by entropy ([4](#bib-simultaneous), Proposition 3.17) applies to the product only across a region that contains the regions of both inputs, and that there it is not smaller than the lower bound; the preprint itself notes that an entropy bound for the product does not decide this step. The second AI system repeated the computations of the report. With a program of its own it confirmed the integral identity behind the first lemma for $K\le5$, the exact constant $2K(1-4^{-K}\binom{2K}{K})$ for $K\le50$ with its two bounds, and the limit of the degree counts from which the constant arises. It read the three statements, the proof of the first lemma, the last two parts of the proof of the second and the end of the proof of the third, and the definition and the statement on which the answer to the objection rests, and it agrees that the entropy bound does not apply across the output region alone. It did not check the reconstruction of ([4](#bib-simultaneous), Section 12), the first three parts of the proof of the second lemma, the comparison between rings and finite fields in the proof of the third, the rest of the answer to the objection, or the fit with the two places where the bound is used. This report is an informal evaluation as well.

*ASHI* Section 8 derives Theorem 8.4. It applies Eq. (5.1) to a test built from the system of Section 7, evaluates the two sides with the results of Sections 5 to 7, and passes to the limit in the parameter $G$. The same model read this section once, in a new session that had the statement of the theorem and two numerical items from the first reading and not its account of the proof, and took as given the results discussed in the preceding paragraphs. It reported that it found no new gap in the section, and it does not regard this as a verification of the theorem. This verdict is conditional as well, on all of the preceding links and on rules taken from ([4](#bib-simultaneous), Sections 3–6 and 10). According to the report, Eq. (5.1) is applied once in the section, with all places, in the proof of *ASHI* Proposition 8.8; the terms that grow with $G$ occur on both sides with equal coefficients and cancel before the limit, so that no bounded error is left over; and for blocks of rank one, vanishing weights and the standard metric the whole statement follows from nonnegativity of the energy on real step profiles, by the argument of Propositions [9.1](#prop:overlap) and [9.2](#prop:pos), extended to pivots that are not units. The steps that the report regards as most exposed are two places in which a quantity computed from lengths is used as a lower bound for a cost (the proofs of *ASHI* Eqs. (8.11) and (8.19)); they rest on the rules for attaching readings and for independent inputs ([4](#bib-simultaneous), Proposition 6.19 and Lemma 6.24); a later reading of these rules is described below. The session computed the energy for $\mathbb Q(i)$ and $\mathbb Q(\zeta_8)$ in two ways, compared it with sums over zeros, and searched about 146,000 profiles without finding a negative value; these tests concern the statement and compute no cost. The second AI system repeated the computations, including the lists of zeros. Five of the seven programs of the report run only with the version of the SymPy library that the session used (1.14) and not with an earlier one (1.12), which lacks a function that they call; these five were therefore repeated with one version only. Seven of the energies agree to twelve digits with values that it had computed earlier from the Lean definitions of this project. By hand it added the inequalities (8.10), (8.13), (8.14) and (8.16)–(8.20) as printed and obtained (8.21) with the cancellations as stated, and it followed the scaling argument of *ASHI* Section 8.6 and the reduction for blocks of rank one; with a program of its own it tested two facts of linear algebra used in that reduction on random cases. It did not check the arguments about costs by which the individual inequalities are proved, the part of *ASHI* Lemma 8.6 for rank two, or the list of results taken from elsewhere. This report is an informal evaluation as well. With it, every section on the way from the Lean theorem named above to *ASHI* Theorem 8.4 has had at least one reading by an AI system, each conditional on the links before it. All of these sections draw on the calculus of readings ([4](#bib-simultaneous), Sections 3–10); the next two paragraphs describe two further readings of it.

The capacities that enter all of these sections are normalized by two results of the calculus of readings. The first gives the capacity of a query on each sector as an integral against one explicit measure on the plane ([4](#bib-simultaneous), Theorem 7.12). The second extends this to the readings described by bounded profiles: capacities and defects are integrals of the profiles, and joins and meets of readings correspond to pointwise maxima and minima ([4](#bib-simultaneous), Theorem 8.2). The same model read the two sections that prove them ([4](#bib-simultaneous), Sections 7 and 8) once, in a new session that had the verdict and the lists of an earlier reading and not its notes on these proofs. It reported that it found no step left open in the proofs of the two theorems. This verdict is conditional as well: the proofs use rules from ([4](#bib-simultaneous), Sections 2–5), which the session took as stated and of which it reread some proofs on the way. According to the report, the step on which the normalization of every capacity depends is one comparison in the proof of ([4](#bib-simultaneous), Proposition 7.6); the formula for a single sector follows from the total over the circle by a uniqueness statement of analysis ([4](#bib-simultaneous), Lemma 7.13), which uses no rotational symmetry of the functionals; every equality in the two sections is obtained from two opposite inequalities, for meets as for joins; and the first theorem is an equality only in the limit in which the precision and the number of residues grow. For labels in a fixed finite field the formula would exceed the upper bound for the cost of copying the label, and the preprint claims only bounds from both sides in that case. The session could not compute any of these capacities independently of the calculus, and an attempt to test the uniqueness statement by linear programming on a discretization decided nothing, as the report says. The second AI system repeated the computations of the report. With a program of its own it confirmed the density of the measure by two routes, its tail, the integrals that give the total over the circle, the Fourier coefficients on which the uniqueness statement rests, and the identity of Mellin transforms by which the proof identifies the measure. It followed by hand the proofs of ([4](#bib-simultaneous), Lemma 7.13), of ([4](#bib-simultaneous), Theorem 7.12) from it, of ([4](#bib-simultaneous), Propositions 7.6 and 8.5 and Lemma 8.6) and of the first half of the inversion argument of ([4](#bib-simultaneous), Section 8.4), and found no error in them, given the results which they cite. It had Lean print twelve statements of the library that the report names, against the build described above; they concern the same measure for prime fields, with a uniqueness theorem for measures, and the eight among them whose axioms it also had printed depend only on the three axioms named above. By the report's reading of the source, the library contains neither the uniqueness statement for sectors nor the second theorem; the second AI system did not check that. Nor did it check ([4](#bib-simultaneous), Lemmas 7.3 and 7.5), parts of ([4](#bib-simultaneous), Proposition 7.9), the rest of ([4](#bib-simultaneous), Section 8.4), the rules taken from ([4](#bib-simultaneous), Sections 2–5), or the fit of the two theorems with their later uses. This report is an informal evaluation as well.

A capacity bounds the cost of a reading from above. Three groups of rules of the calculus turn capacities into statements about costs and carry them from one limit to the next: an upper bound for the cost of copying a value in terms of its entropy ([4](#bib-simultaneous), Proposition 3.17); the rules by which readings may be attached in any order, and by which the cost of readings on a combination of independent inputs is at least their cost when one of the inputs is set to zero ([4](#bib-simultaneous), Proposition 6.19, Lemmas 6.24 and 6.25); and the rules for readings with a fixed profile in the second limit ([4](#bib-simultaneous), Theorem 10.3). The same model read these proofs once, in a new session, from which an earlier answer to the objection described above was withheld until its own verdict was written. It reported that it found no gap in these results within the scope in which they are stated, and that the two steps of *ASHI* Section 8 named above use them within that scope. This verdict is conditional as well: the third group of rules takes as given the theorems of the preceding paragraph and the rule for readings on products ([4](#bib-simultaneous), Section 9), a reading of which is described in the next paragraph, and the two steps of *ASHI* Section 8 depend in addition on the equalities for costs which they take from *ASHI* Sections 6 and 7. According to the report, the entropy bound holds for the uniform distribution of the variables whatever the other factors of the tensor are, and in a family of examples that can be computed exactly it is attained in the limit; the lower bound for independent inputs is proved by convexity in a translation of one of the two contexts; it would be false for the product of two variables read in one and the same sector, a case which the definition of a multiplication gate excludes, since the sector of its output lies strictly between the sectors of its inputs; and an equality passes from the first limit to the second, while a rule of the first limit may be applied to readings that are free only in the second after representatives of them have been attached. We had put a second objection, a gate one of whose inputs is the sum of an independent input and a constant. The report answers that with the independent input set to zero the output carries nothing across its sector, so that the lower bound is zero and does not contradict the entropy bound. The second AI system repeated the computations of the report. With a program of its own it reproduced the family of examples (eighteen values and their limit) and a second example with points in general position, enumerated exactly a model in which costs are conditional entropies (there the lower bound holds in every case for sums, and fails for the product in the cases which the report gives), and confirmed the rate at which the density of the measure tends to one. It followed by hand the proofs of ([4](#bib-simultaneous), Lemmas 3.4 and 3.14, Propositions 3.5, 3.15 and 3.17), of ([4](#bib-simultaneous), Proposition 6.19, Lemmas 6.21, 6.24 and 6.25 and Proposition 6.23) and of ([4](#bib-simultaneous), Theorem 10.3), and the two passages of *ASHI* Section 8, and found no error in them, given the results which they cite. It did not check the construction of the outputs of gates ([4](#bib-simultaneous), Lemma 6.7), the geometry behind the limit that defines the values ([4](#bib-simultaneous), Section 3.3), the passage of the rules to limits ([4](#bib-simultaneous), Propositions 5.11 and 5.12), or the account which the report gives of the other places where the rules are used. This report is an informal evaluation as well.

One rule of the calculus says when a reading on a product of values is free once readings on the factors have been made ([4](#bib-simultaneous), Theorem 9.3 and Corollaries 9.4 and 9.5): it suffices that an inequality between the profiles of the readings holds for every way of writing a point of the plane as a sum of points, one for each factor, with a correction, when a factor is repeated, equal to the valuation of a multinomial coefficient. The rules for the second limit and the residue saturation theorem depend on it, and its proof is repeated for the profiles on Witt vectors. The same model read the section that proves it ([4](#bib-simultaneous), Section 9) once, in a new session, from which the notes of an earlier reading on this argument were withheld until its own verdict was written. It reported that it found no gap in the theorem and its two corollaries. This verdict is conditional as well: the proof uses rules from ([4](#bib-simultaneous), Sections 3–8), which the session took as stated; of these the report names the rule for multiplication by a scalar ([4](#bib-simultaneous), Theorem 8.2), the bound for the cost of one reading when another is free ([4](#bib-simultaneous), Proposition 4.13) and the transfer of a reading along a homomorphism ([4](#bib-simultaneous), Proposition 4.27) as those on which most depends. According to the report, the proof writes each factor as a sum of auxiliary values, one for each of finitely many cells of the plane; in each term of the expanded product the shifts which the cells introduce cancel exactly against the valuations of the scalars, and the valuation of the multinomial coefficient is counted once; the two steps in which it would have expected an error to hide, and found none, are the formula for a reading transferred along multiplication by a scalar, with the decomposition built on it ([4](#bib-simultaneous), Lemma 9.7), and the passage from semicontinuous profiles to measurable ones; the rule for a power ([4](#bib-simultaneous), Corollary 9.5) has a hypothesis that bounds the reading on the power, and the report gives a profile for which the inequality of the rule fails without it, which shows that the hypothesis is needed for this proof and not that the conclusion fails without it; and where the proof is repeated for Witt vectors ([20](#bib-windows), Lemma 8.19), ([4](#bib-simultaneous), Proposition 15.11), it needs further properties of the readings used there, whose proofs the session read only in outline. We had asked whether the upper bound which the rule gives could fall below the lower bound for the coefficients of a product of two polynomials described above. The report shows that it cannot: for polynomials with $K$ coefficients, the capacity which the rule requires of the readings on the factors is at least $2K$ times the capacity of a reading on one coefficient, while the lower bound has the constant $2K(1-4^{-K}\binom{2K}{K})$, and the relative difference $4^{-K}\binom{2K}{K}$ decreases like $K^{-1/2}$. The second AI system repeated the computations of the report. With a program of its own it confirmed the formula for the valuations of the multinomial coefficients for all divisions of exponents up to twenty at six primes, on random profiles the statement that it suffices to test divisions into powers of the prime ([4](#bib-simultaneous), Remark 9.6), the inequality of the rule for a power and its failure without the hypothesis, the two worked examples of the report, and the two bounds between which the report places the required capacity. It followed by hand the whole section, the proofs of the two rules for queries on which it rests ([4](#bib-simultaneous), Proposition 7.9), the repetition of the proof in ([20](#bib-windows), Lemma 8.19) and the part of the proof of ([4](#bib-simultaneous), Theorem 10.3) that uses the rule, and found no error in them, given the results which they cite. It had Lean print ten statements of the library that the report names, against the build described above; they include the rule for products of the earlier calculus for prime fields, and the five among them whose axioms it also had printed depend only on the three axioms named above. By the report's reading of the source, the library has no counterpart of the steps that are new in this section; the second AI system did not check that. Nor did it check the fit of the rule with its other uses, the repetition of the proof in ([4](#bib-simultaneous), Proposition 15.11), the linear programs of the report as optimizations, its arguments on sets of measure zero and on the order of the limits, or the comparison which it makes with the earlier form of the rule ([5](#bib-erh)). This report is an informal evaluation as well.

*ASHI* Sections 7 and 8 take their lower bounds for costs at the finite places from one statement. Independent new residues are lifted to the ring of integers or to a quotient of high precision, by lifts that may depend on all the variables, and a local reading is made on each lift, from the level at which the residues are given up to a higher level; the statement is that the cost of all these readings together is the sum of their capacities, however high the upper levels are within the range which the definition allows (the last part of *ASHI* Theorem 6.8, which extends ([20](#bib-windows), Lemma 8.10)). The same model read the two proofs once, in a new session, from which the notes of the reading of *ASHI* Section 6 on these proofs were withheld until its own verdict was written. It reported that it found no gap in them. This verdict is conditional as well: the session took as given the calculus of readings and the results on which the equality for nearby levels rests ([20](#bib-windows), Lemmas 8.19 and 8.20), ([4](#bib-simultaneous), Theorem 10.6), and it names the first part of that theorem as the premise that most needs a second reading. According to the report, the proof has three steps. When the upper level of a reading is close to the lower one, the reading depends only on the residue of the lift, so that the readings are then readings of the independent residues themselves, and their cost is the sum of the capacities, whatever the dependence of the lifts. For all upper levels the same linear function of them bounds the cost from above. And the cost is a convex function of the upper levels, because a reading with a lower upper level is a translate of one fixed reading, combined with what is given at the lower level, and the value of a context with readings is a convex function of the translations of the readings ([4](#bib-simultaneous), Proposition 6.23), a consequence of the convexity of the value of a fixed tensor in the positions of its legs ([4](#bib-simultaneous), Lemma 2.1); a convex function that lies below a linear one and agrees with it near one end of a segment agrees with it on the whole segment. The dependence of the lifts on the other variables plays no part in the first step, and in the other two the lifts are fixed data of a comparison. The report also gives a model in which costs are conditional entropies, and in which each of two lifts alone attains its capacity while the two together do not; in that model the readings with different upper levels are not translates of one reading, which is the property on which the proof turns. The session could not compute the cost of a reading with a high upper level by a means independent of the calculus. The second AI system repeated the computations of the report. With a program of its own it checked the polynomial identities on which the first step rests, for Witt vectors of length up to thirty, the ramified example which ([20](#bib-windows)) gives after the lemma, the entropy model, and the convexity of the cost of fixed observations in that model. It followed by hand the whole proof of ([20](#bib-windows), Lemma 8.10), the proof of the lemma on capacities which it cites ([20](#bib-windows), Lemma 8.21), the convexity statement ([4](#bib-simultaneous), Proposition 6.23) in the case of readings on values of the context, and three of the places at which ([20](#bib-windows)) applies the lemma, and found no error in them, given the results which they cite; it read the proof of the last part of *ASHI* Theorem 6.8 with *ASHI* Lemma 6.14 and Corollary 6.15. It did not check the convexity statement in the case of readings on terms of a circuit, the statement that the readings do not depend on the precision of the lifts, the consequences which the report derives from the statement, or, beyond what is said in the preceding paragraphs, the uses in *ASHI* Sections 7 and 8. This report is an informal evaluation as well.

The calculus of readings begins with the definitions of a reading and of its cost, and with a few rules ([4](#bib-simultaneous), Sections 4.1–4.5 and 5.1–5.4): a cost is never negative; a reading that is free once another free reading has been attached is itself free; the cost of one reading in a context in which another is free is at most a quantity computed from the two readings alone, and this bound is attained; the cost of a reading on a sum of values from two separate contexts is at least its cost on one of them; and the length of a reading and the bound just named are additive when the sector of the reading is divided. Three of the earlier sessions had gone through these proofs on the way to their own subjects. The same model read them once as its subject, in a new session, from which the notes of those sessions on these proofs were withheld until its own verdict was written; it also read the proof of the statement from which their inequalities are derived, that the value of a fixed tensor is a convex function of the positions of its legs ([4](#bib-simultaneous), Lemma 2.1). It reported that it found no gap in these proofs and no counterexample to a rule. This verdict is conditional as well: it takes as given the defining properties of the functionals ([4](#bib-simultaneous), Definitions 1.1 and 1.2) and the results on the limit that defines the values ([4](#bib-simultaneous), Section 3). According to the report, the rule on which most depends is the lower bound for a sum ([4](#bib-simultaneous), Lemma 4.12), from which the later lower bounds for costs come; every use of convexity is for one fixed tensor; every equality in these sections is proved in both directions, and the statements that are inequalities are used later only as inequalities; the statements of ([4](#bib-simultaneous), Sections 3–5) do not depend on one another in a circle; and for several of the hypotheses in the definition of a reading and in the rules it gives an explicit example in which a rule fails once the hypothesis is dropped. In a class of contexts in which the defining properties determine every value, the session computed costs exactly in 210 random cases and found no violation of a rule; it also proved a formula for the values in a further class, and with it tested cases which the first class does not reach. These tests concern contexts built from copies of the variables; the report names the evaluation of a functional on a tensor of another kind as something that remains to be done. By its reading of the source, OpenAI's library has counterparts of four of these rules for the earlier calculus, a weaker form of the lower bound for a sum, and no counterpart of the additivity over sectors. The second AI system repeated the computations of the report. With a program of its own it checked the identity of exterior algebra on which the proof of the convexity lemma rests, the choice of degrees in that proof and its recurrence on random rational values, the limit that defines the width in a sector, the formula for the cost of a copy at a second point when a copy at a first point has been made, and twenty values of the report, which it recomputed from the report's formulas. It followed by hand the proofs of ([4](#bib-simultaneous), Proposition 4.7, Lemmas 4.9 and 4.12, Propositions 4.13 and 4.16), of the rules for lists of readings, of ([4](#bib-simultaneous), Lemma 5.2 and Theorems 5.3 and 5.5), and the whole proof of ([4](#bib-simultaneous), Lemma 2.1), and found no error in them, given the results which they cite. It had Lean print thirteen statements of the library that the report names, against the build described above; they read as the report says, and the five among them whose axioms it also had printed depend only on the three axioms named above. It did not check the proof of the session's own formula, most of its examples with a hypothesis dropped, ([4](#bib-simultaneous), Proposition 5.8), the account which the report gives of the later uses, or the statement about what the library lacks. This report is an informal evaluation as well. With these readings, each section of the calculus of readings ([4](#bib-simultaneous), Sections 3–9) has had a reading of its own by an AI system, in whole or in the parts named in the preceding paragraphs, as have the results named there from ([4](#bib-simultaneous), Sections 2, 10, 12 and 13). Every one of these readings is conditional on the results below it, and none is a verification. More than one of the reports points to the same premise at the finite places, and the report on the readings on lifts names it as the one that most needs a second reading: residue saturation ([4](#bib-simultaneous), Theorem 10.6), with the lemma on weighted profiles ([20](#bib-windows), Lemma 8.19). The next paragraph describes a second reading of these results.

Residue saturation ([4](#bib-simultaneous), Theorem 10.6) concerns a value that lies in a fixed set of representatives of a finite field of $q$ elements. Its first part says that a reading of constant height on a set of radii that meets almost every orbit of multiplication by $q$ exactly once is equivalent to a copy of the value at that height, whatever else the value depends on; its second part says that on a new value a reading whose profile exceeds the given level only on such a set costs its capacity. The lemma on weighted profiles ([20](#bib-windows), Lemma 8.19) gives the readings on Witt vectors of finite length, with their capacities and their behaviour under multiplication by a scalar, under products and under the shift, and literal saturation ([20](#bib-windows), Lemma 8.20) carries residue saturation over to Witt vectors with entries in a finite field. These three results have since had a second reading. The same model read their proofs once, in a new session, from which the accounts which two earlier sessions had given of these proofs were withheld until its own verdict was written. It reported that it found no gap in them and, after it had opened the earlier accounts, that its calculations agree with theirs. This verdict is conditional as well: the session took as given the rules of the calculus which the proofs use, among them the rule for a power ([4](#bib-simultaneous), Corollary 9.5), the theorem on readings with bounded profiles ([4](#bib-simultaneous), Theorem 8.2), the bound for the cost of one reading when another is free ([4](#bib-simultaneous), Proposition 4.13) and the bound for the cost of a copy of a value when a query on it is free ([4](#bib-simultaneous), Proposition 7.9). According to the report, the proof of the first part raises a copy of the value from the given level to the height of the reading in small steps. In each step the reading is carried from the set on which it is given to the multiples of that set by powers of $q$, up to a chosen radius, by the rule for a power, applied to the powers $x^{q^j}$ of the value $x$, which have the same residue as $x$. This makes a query on the value free up to that radius, and two costs remain, one for the part of the query beyond the radius and one for the copy; both are proportional to the height of the step, so that the number of steps does not enter the total. The order of the limits matters: the radius grows first, within each system of the first limit, where the measure of the part beyond it is finite and tends to zero, and the passage to the second limit is made afterwards; in the second limit the measure beyond every radius is infinite. The report names as the step on which most depends the use of the rule for a power: the number of its applications grows without bound, so that the argument needs the rule to hold with no loss at all, as it is stated. The first reading had put the formula for the capacity of a query on a sector ([4](#bib-simultaneous), Theorem 7.12) in that place; the two reports differ in this ranking and not in their calculations. For the lemma on weighted profiles the report finds that the capacity is proved as an equality, and that the statement on the shift follows from two upper bounds whose capacities add up to the capacity of one query, so that both are attained. The tests of the session are exact computations with lifts of residues in rings with and without ramification for $q=4,8,9,25,27$, with Witt polynomials in four cases, and with two models in which costs are conditional entropies; none of them evaluates a functional, and the report says so. The second AI system repeated the computations of the report. With programs of its own it checked, in number fields that are ramified at the prime and have residue fields of these five orders, that for lifts $x$ of residues the valuation of $x^{q^j}-x$ is the same for every $j$ tested ($j\le3$, and $j\le2$ for the two largest residue fields), and that the determinant used for the copy is a unit; the Witt polynomials in two ramified cases; the numbers of the tests of the report; and, numerically, the behaviour of the measure beyond a radius on which the order of the limits rests. It followed by hand the whole proof of ([4](#bib-simultaneous), Theorem 10.6), both parts and the remarks that follow it, and in the proof of ([20](#bib-windows), Lemma 8.19) the part on the shift; it read the other parts of that proof, of which it had followed the part on products for an earlier report; and it found no error in them, given the results which they cite. It did not check the reconstruction which the report gives of the capacity of the readings on Witt vectors, of ([20](#bib-windows), Lemma 8.20) and of the passage of readings to a quotient, its section on *ASHI* Lemma 6.4, or the fit which it reports with the uses in *ASHI*. This report is an informal evaluation as well.

*ASHI* Section 6 cites the two companion preprints in two ways: for results which it uses, and for earlier forms of its own statements ([20](#bib-windows), Section 8), ([4](#bib-simultaneous), Section 15), which it proves again in greater generality. The same model went through these citations once, in a new session, from which the list of the cited results made by the reading of *ASHI* Section 6 and the notes of two earlier sessions on some of the proofs were withheld until its own verdict was written. It classified each citation, read the results of the first kind that had not been the subject of a reading and the proofs of the earlier forms, and compared the formulas of *ASHI* Section 6 with the earlier ones where both apply. It reported that it found no cited result that fails where *ASHI* Section 6 uses it, and no disagreement between the formulas. This verdict is conditional as well, on the calculus of readings and on the results of the preceding paragraph. According to the report, most of the citations are comparisons or repetitions of a method. Of the results that the section uses, those that had not been read are the tilt of the ring of integers of $\mathbb C_p$ with its evaluation map and the lemma on the kernel of the evaluation map on Witt vectors of the tilt ([20](#bib-windows), Section 2.1 and Lemma 2.7), of which the section needs only a part, and the introductory part of ([20](#bib-windows), Section 8.6); the session read them and reports no gap. Of seven formulas compared, five agree and two are stronger in *ASHI*: the bounds for the effect of multiplication by a scalar, which are sharper in *ASHI* for readings of order one and there already follow from the algebra of ([20](#bib-windows)), and the overlap above a prefix, for which *ASHI* has an equality and ([20](#bib-windows), Theorem 8.16) a lower bound. The report proves that the equality implies the lower bound and gives an example in which the two differ. The count of contacts of *ASHI* Section 6 for one interval is the correction term of ([20](#bib-windows), Proposition 8.14), as *ASHI* itself says. The session read the proofs of the earlier forms once and reports no gap in them; one of them ([4](#bib-simultaneous), Proposition 15.11) it read only in outline. Its tests, of contacts, of lengths of modules in exact models over three local fields and of determinants, compute no capacity of a functional. The second AI system repeated the computations of the report. Two of the three programs of the report run only with the version of the SymPy library that the session used (1.14) and not with an earlier one (1.12), which lacks an option that they use; these two were therefore repeated with one version only. With programs of its own it checked that the count of contacts for one interval, computed from the definition in *ASHI*, equals that correction term on 4,000 random intervals; the length of the module from which the report derives the inequality between the two statements on the overlap, in 132 cases by enumeration; the arithmetic of the example; and, for eleven Eisenstein polynomials, the facts about the different which the proof of ([20](#bib-windows), Lemma 2.7) uses. It followed by hand ([20](#bib-windows), Section 2.1) and the whole proof of ([20](#bib-windows), Lemma 2.7), and found no error in them, given the results which they cite. It did not check the readings which the session made of the proofs of the earlier forms, the other five comparisons, the proof that the equality implies the lower bound beyond the length and the example just named, or the classification citation by citation. This report is an informal evaluation as well. With the readings of this paragraph and of the preceding one, residue saturation and the two lemmas on Witt vectors that go with it have had two readings by an AI system, and the results which *ASHI* Section 6 uses from ([20](#bib-windows), Section 2) have had at least one. The results that lead from ([4](#bib-simultaneous), Theorem 2.11) to *ASHI* Theorem 8.4 are not covered by the library, by its scope statement for these three preprints, and we have not verified any of them. This refers to the library at the commit named in ([2](#bib-ashi)); the extension of the library that was released under the date 19 December 2026 ([24](#bib-oairelease)) was not examined for counterparts of these results. By Corollary [9.4](#cor:strength), the truth of *ASHI* Theorem 8.4 in this special case is equivalent to condition (3) for every such $E$. The generalization of Chen ([15](#bib-chenrank), Theorem 9.1) mentioned at the beginning of this subsection follows the proof of *ASHI* Proposition 8.8 and uses *ASHI* Theorem 7.4 and Lemma 8.9; we have not verified it either.

**Unconditional cases and the restriction to steps.**

The comparison holds unconditionally when all leaves are supported in one log window $[a,a+w]$ with $w\le1/32$. Indeed, for a real step $u$ supported there, Cauchy–Schwarz gives $|P_\sigma(u;x)|\le e^{-x/2}r(u^2)$, no prime power fits in the window, the equal-level contact is at most $\tfrac12\delta_Er(u^2)$ by Hilbert's formula, and $|b(u)r(u)|/e\le2w\,r(u^2)$; hence

$$
2\mathcal W_E(u)\ \ge\ r(u^2)\big(-\gamma_{\mathrm E}-\log2\pi-\log(1-e^{-w})-5w\big)>0\qquad(u\ne0),
$$

and Proposition [9.2](#prop:pos) applies. In the other direction, the identities `infinite_eq` and `finite_eq` are imposed on steps only, and this is necessary. There are bounded measurable profiles of compact support, with rapidly oscillating indicators on dyadic blocks, for which the singular integral in $A_\Gamma$ diverges, whereas Lean's integral of a non-integrable function is zero by convention; an identity on all admissible profiles would not express the analytic form. Every profile used by the chain is a step.

**Recorded numerical diagnostics.**

The following are recorded finite computations. Their scripts are not part of this release, and they test normalizations; they are not evidence for `SC`.

1. For six parameter triples $(A,e^{-\beta},X)$ the direct value of $W_{\mathbb Q}(D_X)$ was compared with the zero side of `FullCarry`, computed from certified ball enclosures of all $49{,}395$ zeros of $\zeta$ with $0<\operatorname{Im}\rho<40000$ and an explicit bound for the tail. The two sides agree within the rigorous radius, which ranges from $1.1\cdot10^{-7}$ to $7.3\cdot10^{-4}$. A second implementation written from the Lean definitions agrees for five parameter choices with relative difference below $3\cdot10^{-6}$.

1. For $E=\mathbb Q(i)$ and four step profiles, including overlapping supports on the two labels and contacts at the primes $2$, $3$ and $5$, the direct value of $\mathcal W_E$ agrees with the right side of Proposition [9.3](#prop:explicit), summed over the zeros of $\zeta$ and of the Dirichlet $L$-function of conductor $4$ up to height $1500$, with relative difference at most $1.4\cdot10^{-5}$, the size of the truncation error.

1. For $\mathbb Q(i)$, $\mathbb Q(\zeta_3)$, $\mathbb Q(\zeta_8)$ and the splitting field of $x^3-2$, an exhaustive search over two-cell grids with $|I|,m\le3$, $Z\le3$ and rows with entries in $\{-1,0,1\}$ evaluated $16{,}539{,}872$ order configurations of `SC` and found no negative margin; the smallest nonzero margin was $0.019$. By Corollary [9.4](#cor:strength) a failure of `SC` would correspond to a zero off the line or a pole, which a search of this size cannot detect.

<a name="sec:appendix"></a>

## A. Finite diagnostics and verification scope

This appendix is a check of normalizations and example data, not evidence for a limiting assertion by extrapolation. Table [2](#tab:fold) gives finite-prime prices; Table [3](#tab:carry) gives the scalar carry decay diagnostics; its last column was recomputed in 40-digit arithmetic from the closed forms for step profiles, with a script that is not part of this release. The explicit-formula tests in Table [7](#tab:gaussian) are recorded finite Gaussian computations on the actual small extensions, not simulated class draws.

<a name="tab:gaussian"></a>

**Table 7.** Finite Gaussian checks of the two sides of [(9)](#eq:explicit), with signed-divisor terms included.

| Field | Gaussian width | Ordinates counted | Absolute residual |
| --- | ---: | ---: | ---: |
| $\mathbb Q(\zeta_5)$ | $0.55$ | $38$ | $1.3406\times10^{-17}$ |
| $\mathbb Q(\zeta_5)$ | $0.30$ | $84$ | $9.5833\times10^{-18}$ |
| $\mathbb Q(\sqrt[3]{2},\zeta_3)$ | $0.45$ | $54$ | $1.774\times10^{-17}$ |
| $\mathbb Q(\sqrt[3]{2},\zeta_3)$ | $0.60$ | $36$ | $1.1502\times10^{-17}$ |

For $S_3$ the discriminant is $-34992=-2^4 3^7$, and Artin conductors in order trivial, sign and standard are $(1,3,108)$. The ramification indices and different exponents at $2$ and $3$ are $(3,2)$ and $(6,7)$ respectively; the nontrivial lower group orders at $3$ are $6,3$. In the kernel of Proposition [8.2](#prop:conductor), a transposition gives $-\log3/6$, and a 3-cycle gives $\log(3/108)/6$. Independent finite contact checks verified $|W_E-6W_{\mathbb Q}|<1.2\times10^{-64}$ on sample profiles, testing the different cancellation at both a tame and a wild prime. On $C_4$ the four conductors are $(1,5,5,5)$, so the conductor–discriminant product is $125$ and the off-identity conductor-kernel entries are all $-\log5/4$.

For the $S_3$ harmonic check, use $K=3$, $T=9$, the right-anchored harmonic envelope and $\psi(\tau)=e^{2\pi i\tau(0)/3}$. Classify $p>3$ by the number of roots of $x^3-2$ modulo $p$. At delay $0<h\le T$ the envelope overlap is $h^{-1}\log((1+T-h)(1+h)/(1+T))$. Table [8](#tab:s3) contains the two-phase means before baseline subtraction. The $A_5$ check uses the splitting field of $x^5+20x+16$ (Galois order $60$), the exact five-class table with class sizes $1,15,20,12,12$, and sample Frobenius factorizations below $20{,}000$. Squaring exchanges the two $5$-cycle classes, sends involutions to the identity, and leaves the $3$-cycle class invariant. The character and Schur tests include the degree-five and both degree-three irreducibles. A nonreal $C_3$ Fourier check detects a reversed target height, which tests with only real group characters would miss.

<a name="tab:s3"></a>

**Table 8.** Prime-power normalization test for $S_3$ at $T=9$.

| $\gamma$ | $C_1$ | $C_2$ | $\sum_{j\ge3}C_j$ |
| ---: | ---: | ---: | ---: |
| $0$ | $110.76973707$ | $3.26126419$ | $0.58723706$ |
| $2.75$ | $110.10769827$ | $2.54833975$ | $0.44440432$ |

The half-square comparison is between an independent positive-ray quadrature of the singular resolvent and $B_\epsilon^2/2$, agreeing to at least 79 decimal digits in the four recorded examples (Table [9](#tab:harm)); the exact identity in the proof is from the triangle and does not require numerical precision. The public static checker does not calculate these values.

<a name="tab:harm"></a>

**Table 9.** Damped harmonic quadratures (rounded masses).

| $\epsilon$ | $B_\epsilon$ |
| ---: | ---: |
| $10^{-1}$ | $2.01464254470845$ |
| $10^{-3}$ | $6.33787407032549$ |
| $10^{-6}$ | $13.238309131365$ |
| $10^{-9}$ | $20.1460501931909$ |

<a name="sec:bridge"></a>

## B. From the Lean product test to the simultaneous comparison

This appendix gives the argument referred to in Section [9.4](#sec:status): the Lean theorem `ColdPrice.exists_pf` of OpenAI's library implies the simultaneous adelic comparison ([4](#bib-simultaneous), Theorem 1.3). We use the terms of ([4](#bib-simultaneous), Section 1): placed tensors, tensor functionals ([4](#bib-simultaneous), Definition 1.2), geometric functionals over $\overline{\mathbb Q}$, local functionals of scale $\lambda$ at a place, the weights $n_w$ and the archimedean size $h_\infty$. Only the product test below is a Lean theorem. Its translation into these terms rests on a comparison of the Lean definitions with those of the preprint that was made by reading, and the proof of Proposition [B.1](#prop:bridge) is a written proof.

**The product test.**

Let $H$ be a geometric tensor functional over $\overline{\mathbb Q}$. We say that $H$ *passes the product test* if the following holds for every number field $K\subset\overline{\mathbb Q}$, every finite set $S$ of finite places of $K$ and every finite list $T_1,\dots,T_m$ of nonzero placed tensors over $K$ with integral entries, in which a tensor may occur several times. There are, for each $w\in S$, a place $v_w$ of $\overline{\mathbb Q}$ above $w$ and a local tensor functional $P_w$ at $v_w$ of scale one such that $P_w(T)\le H(T)$ for every placed tensor $T$ over $\overline{\mathbb Q}$ whose entries are integral at $v_w$, and

$$
\sum_{i=1}^m\Bigl(\sum_{w\in S}n_w\bigl(H(T_i)-P_w(T_i)\bigr)-h_\infty(T_i)\Bigr)\le0 .
$$

The functionals $P_w$ are the same for all $i$; they may depend on the list and on $S$.

In the terms of the Lean library this is the theorem `ProductTest.family_test` of the file `audits/openai_erh_closure/ProductTest.lean`, taken at $t=1$. It holds for every `ColdPrice`, the Lean form of a geometric functional, that satisfies the product formula of the library, and by `ColdPrice.exists_pf` there is one over $\overline{\mathbb Q}$. Its proof applies the product formula to the tensor product $T_1\otimes\dots\otimes T_m$ and uses that prices and the archimedean term are additive on tensor products. In the translation, a placed tensor is an array on a layout in the plane (`Layout`), a tensor functional is a `Price` for the width `Flat.width`, the pair $(v_w,P_w)$ is a `Sample`, and $n_w$ and $h_\infty$ are `Place.weight` and `Price.arch`. The absolute value at a finite place is normalized in the library, as in the preprint, by $|p|=p^{-1}$.

<a name="prop:bridge"></a>

**Proposition B.1.**

Let $H$ be a geometric tensor functional over $\overline{\mathbb Q}$ that passes the product test. Then there are, for each prime $p$, a Borel probability law on pairs $(v,P_1)$ such that $H$ and these laws have all the properties stated in ([4](#bib-simultaneous), Theorem 1.3).

*Proof.*

For a prime $p$ let $C_p$ be the set of pairs $(v,P)$ of a place $v\mid p$ of $\overline{\mathbb Q}$ and a local tensor functional $P$ at $v$ of scale one such that $P(T)\le H(T)$ for every $T$ whose entries are integral at $v$. The places of $\overline{\mathbb Q}$ above $p$ form a compact metrizable space, the inverse limit of the finite sets of places above $p$ of the number fields. Let $T$ be a nonzero tensor with $N$ entries $c_j$ and legs at a set $S$ of points. The bounds from entries ([4](#bib-simultaneous), Section 1.2) give $\max_j\log|c_j|_v\le P(T)\le\max_j\log|c_j|_v+W(S)\log N$, and the entries lie in one number field, which has finitely many places above $p$. Hence $P(T)$ lies in a bounded interval that depends only on $T$ and $p$. Each rule of ([4](#bib-simultaneous), Definition 1.2), and the bound by $H$, is a closed condition on $(v,P)$ for pointwise convergence: it involves finitely many values, and a hypothesis of integrality at $v$ holds on a set of places that is open and closed. A functional is determined by its values at rational positions of the legs, because its values are Lipschitz continuous in the positions. Therefore $C_p$ is compact and metrizable. For a place $w\mid p$ of a number field, the set $C_{p,w}$ of the pairs with $v$ above $w$ is open and closed in $C_p$, and it is not empty, by the product test with $S=\{w\}$.

Let $M$ be the product over all primes $p$ of the spaces of Borel probability laws on $C_p$, with the weak topology. It is compact. Consider the following conditions on a family $(\mu_p)_p$ in $M$.

1. For a number field $K$ and a place $w\mid p$ of $K$: $\mu_p(C_{p,w})=n_w$.

1. For a finite set $R$ of primes and a nonzero placed tensor $T$ over $\overline{\mathbb Q}$ with integral entries: $\sum_{p\in R}\int\bigl(H(T)-P(T)\bigr)\,d\mu_p\le h_\infty(T)$.

Each condition defines a closed subset of $M$. The integrand in the second is continuous, and it is nonnegative on $C_p$ because the entries of $T$ are integral at every place.

We show that any finite number of these conditions can be satisfied together. Let $K$ be a number field that contains the fields of the given conditions of the first kind and the entries of the tensors $T_1,\dots,T_m$ of the given conditions of the second kind. Let $R$ be a finite set of primes that contains all primes that occur, and let $S$ be the set of places of $K$ above the primes of $R$. Since the integrands are nonnegative, it suffices to satisfy the conditions of the second kind with this set $R$ for every $T_i$. For $p\in R$ take $\mu_p=\sum_{w\mid p}n_w\mu_{p,w}$, where $w$ runs over the places of $K$ above $p$ and $\mu_{p,w}$ is any law on $C_{p,w}$. Such laws satisfy the conditions of the first kind for $K$, and for its subfields because $\sum_{z\mid w}n_z=n_w$ in an extension of number fields. Let $D\subset\mathbb R^m$ be the set of the vectors $d=(d_i)$ with

$$
d_i=\sum_{p\in R}\int\bigl(H(T_i)-P(T_i)\bigr)\,d\mu_p-h_\infty(T_i)
$$

that are obtained in this way. It is compact and convex. Let $k_1,\dots,k_m$ be nonnegative integers. The product test for the list in which $T_i$ occurs $k_i$ times gives pairs $(v_w,P_w)\in C_{p,w}$, and with the point masses at these pairs it gives a vector $d\in D$ with $\sum_ik_id_i\le0$. Hence $\min_{d\in D}k\cdot d\le0$ for every $k$ with nonnegative rational coordinates, and by continuity for every $k$ with nonnegative real coordinates. Suppose that no vector of $D$ has all its coordinates $\le0$. Let $d^\ast$ be a point of $D$ at which $\frac12\sum_i\max(d_i,0)^2$ is smallest, and put $k_i=\max(d^\ast_i,0)$, so that $k\ne0$. Since $D$ is convex, $k\cdot(d-d^\ast)\ge0$ for every $d\in D$, hence $k\cdot d\ge k\cdot d^\ast=\sum_ik_i^2>0$ on $D$. This is a contradiction. So some $d\in D$ has all its coordinates $\le0$, and the corresponding laws, with arbitrary laws at the primes outside $R$, satisfy the given conditions.

Since $M$ is compact, there is a family $(\mu_p)_p$ that satisfies all the conditions. By the first, the induced place on every number field $K$ has the distribution $(n_w)_{w\mid p}$. In the second, the sum over all primes is the supremum of the sums over finite sets of primes, so $\sum_p\int\bigl(H(T)-P(T)\bigr)\,d\mu_p\le h_\infty(T)$ for every nonzero integral $T$, and $P(T)\le H(T)$ holds for such $T$ at every point of $C_p$. This is the statement of ([4](#bib-simultaneous), Theorem 1.3) at scale one.

For $\lambda>0$ and $(v,P)\in C_p$ put $P_\lambda(T;\mathbf x)=\lambda P(T;\mathbf x/\lambda)$, where $\mathbf x$ is the list of the positions of the legs. Values of $P_\lambda$ add under products, a scalar $c$ has the value $\lambda\log|c|_v$, the integral maps are the same, and $\lambda\operatorname{soft}_{w/\lambda}(a_1,\dots,a_n)=\operatorname{soft}_w(\lambda a_1,\dots,\lambda a_n)$, while the width of a set of points is homogeneous of degree one. So $P_\lambda$ is a local tensor functional at $v$ of scale $\lambda$, and it is continuous in $\lambda$ because $P$ is continuous in the positions. Since $H$ is homogeneous of degree one, $H(T;\mathbf x)-P_\lambda(T;\mathbf x)=\lambda\bigl(H(T;\mathbf x/\lambda)-P(T;\mathbf x/\lambda)\bigr)$, and $h_\infty(T)$ does not depend on the positions. The two inequalities at scale $\lambda$ therefore follow from those at scale one for the tensor placed at $\mathbf x/\lambda$.
$\square$

The proof uses the product test at scale one only, and it does not compare the local functionals that the Lean theorem provides for different lists. It concerns ([4](#bib-simultaneous), Theorem 1.3) alone and gives none of the further assertions of ([3](#bib-adelic), Theorem A.1).

## Use of AI systems

This project was carried out with AI systems under human direction: Anthropic Claude (Opus 5.5 and Fable 5.2), OpenAI Codex (GPT-6.3 Astra and GPT-6.2 Sol) and Google Gemini 4 Neon. They were used to develop the arguments, to write and check the Lean code, to run and check the computations, to check references, to audit one another's output, and to draft this paper. The Lean theorems are checked by the Lean kernel, as recorded in `audits/AUDIT_SUMMARY.md`; the prose arguments have no such check. The mathematics has not been evaluated by a human. This holds for the prose arguments, and also for the question whether the Lean definitions and statements express what is intended, which the kernel does not check.

## References

<a name="bib-alpoge"></a>

**[1]** L. Alpöge, anonymous collaborator, and Claude, *Lean proof archive*, December 2026; independent verification and mirror by A. V. Sutherland, [MIT verification page](https://math.mit.edu/~drew/alpoge-anon-claude/) and [GitHub mirror](https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14) (commit `91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14`). See *project-zeros*, especially `src/P/M32461.lean` (`structure v746865`) and the Frobenius correlation chain ending in `src/P/M45704.lean`. Our local Lean modules restate selected interfaces without importing the upstream archive.

<a name="bib-ashi"></a>

**[2]** OpenAI, *Absolute spectral height inequalities on the projective line*, 14 December 2026, [preprint](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf) (`openai/math` commit `d8a83e95f2784780115951f4e26343f0de305676`). Theorem 8.4 (`thm:D`, Eq. (8.3) `eq:Dcomparison`) is the arithmetic comparison input; Definitions 8.1 and 8.3 (`def:Dpresentation`, `def:Dblocks`), Theorem 5.1 (`thm:A`), Eq. (5.1) (`eq:A-PF`), Theorem 6.8 (`thm:B1`), Definition 6.17 (`def:B6volume`), Lemmas 6.18–6.19 (`lem:B3`, `lem:B6cost`), Proposition 6.20 (`prop:B2`), Theorem 6.21 (`thm:B4`), Theorem 7.4 (`thm:C`), Lemma 8.6 (`lem:Drows`), Remark 8.7 (`rem:Dhalf`), Lemma 9.6 (`lem:E1`), Lemma 9.10 (`lem:E-lift`), and Eq. (9.21) (`E4:det`) specify the conventions. The scope statement of the accompanying Lean release is `lean/docs/385.md` at the same commit.

<a name="bib-adelic"></a>

**[3]** OpenAI, *Adelic comparison for tensors and Hodge filtrations*, 11 December 2026, [preprint](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf).

<a name="bib-simultaneous"></a>

**[4]** OpenAI, *Simultaneous adelic comparison and arithmetic tensor geometry*, 14 December 2026, [preprint](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf).

<a name="bib-erh"></a>

**[5]** OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, 11 December 2026, [preprint](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf).

<a name="bib-liu"></a>

**[6]** B. Liu, *Two alternative proofs of Artin holomorphy and the extended Riemann hypothesis, with applications*, v2, 16 December 2026, [Hexagon 2612.02665v2](https://hexagonmath.org/2612.02665v2) (the first version has the title *Two alternative proofs of Artin holomorphy and applications*), Theorem 2.1, Section 4 (especially (4)), and Sections 5–8. Credited for overlapping scalar-block specialization, interval coefficient, two-window Laplace setup, and signed explicit-formula comparison; no Artin conclusion from that work is taken as an input here.

<a name="bib-murty"></a>

**[7]** M. R. Murty, *Selberg's conjectures and Artin $L$-functions*, Bull. Amer. Math. Soc. (N.S.) 31 (1994), 1–14, Section 3, Theorem 3.1 (primitive-factor criterion; distinct from the finite Gram criterion formalized in Stage 1).

<a name="bib-neukirch"></a>

**[8]** J. Neukirch, *Algebraic Number Theory*, Springer, 1999: Chapter III, Sections 2–3 (different and discriminant, Theorem III.2.9); Chapter VII, Sections 2 and 11–12 (Hecke $L$-series, Brauer induction, Artin $L$-functions, and conductor–discriminant formula, Theorem VII.11.9).

<a name="bib-serre"></a>

**[9]** J.-P. Serre, *Local Fields*, Springer, 1979: Chapter IV, Sections 1–2 (lower ramification groups and Hilbert's different formula, Proposition IV.4) and Chapter VI, Sections 2–3 (local Artin conductor formula and conductor–discriminant relation).

<a name="bib-ik"></a>

**[10]** H. Iwaniec and E. Kowalski, *Analytic Number Theory*, American Mathematical Society, 2004: Chapter 5, Sections 5.1–5.5 (completed $L$-functions, Riemann–von Mangoldt zero count Theorem 5.8, de la Vallée Poussin zero-free region Theorem 5.10, explicit formula Theorem 5.12) and Section 5.13 (Artin $L$-functions and Brauer factorization).

<a name="bib-weil"></a>

**[11]** A. Weil, *Sur les "formules explicites" de la théorie des nombres premiers*, Comm. Sém. Math. Univ. Lund, Tome supplémentaire (1952), 252–265.

<a name="bib-bombieri"></a>

**[12]** E. Bombieri, *Remarks on Weil's quadratic functional in the theory of prime numbers, I*, Atti Accad. Naz. Lincei Rend. Lincei Mat. Appl. (9) 11 (2000), 183–233.

<a name="bib-chen"></a>

**[13]** W. Chen, *Artin holomorphy from a spectral height inequality*, v2, 16 December 2026, [Hexagon 2612.02619v2](https://hexagonmath.org/2612.02619v2), Theorems 1.1 and 1.2, Proposition 3.1, Section 7 and Appendix A. Credited for the derivation of Artin holomorphy from *ASHI* Theorem 10.2 by a signed correlation inequality and a triangular-weight Laplace argument, for a conditional Lean formalization of that deduction, and for the converse by the explicit formula; no conclusion from that work is taken as an input here.

<a name="bib-chenequiv"></a>

**[14]** W. Chen, *Spectral height inequalities equivalent to Artin holomorphy and the generalized Riemann hypothesis*, v1, 17 December 2026, [Hexagon 2612.03294v1](https://hexagonmath.org/2612.03294v1), Theorems 1.1, 2.1 and 9.1 and Proposition 2.3. Credited for the equivalence of the scalar volume comparison with the Riemann hypothesis together with holomorphy and GRH for the Artin $L$-functions of the field, for the four-term identity for the margin of the comparison, and for the pivot overlap inequality in its proof; Propositions [9.1](#prop:overlap) and [9.2](#prop:pos) and Corollary [9.4](#cor:strength) of the present paper are in substance special cases of these results.

<a name="bib-chenrank"></a>

**[15]** W. Chen, *Spectral height inequalities in arbitrary rank*, v1, 16 December 2026, [Hexagon 2612.02852v1](https://hexagonmath.org/2612.02852v1), Theorems 2.1, 8.1 and 9.1.

<a name="bib-liuerh"></a>

**[16]** B. Liu, *An alternative proof of the extended Riemann hypothesis via Frobenius correlations*, v1, 16 December 2026, [Hexagon 2612.02752v1](https://hexagonmath.org/2612.02752v1), Theorem 2.1 and Sections 3 and 5–7.

<a name="bib-nelson"></a>

**[17]** P. D. Nelson (compiler), *Artin's holomorphy conjecture via exercises*, in *GRH and more via exercises*, draft exercise sheets, December 2026, cited in the version that stood on 18 December 2026 ([snapshot kept by the compiler](https://ultronozm.github.io/grh-workbook/artin-original-route/index.html)); see ART 2 (Definition 2.1.1 and Theorem 2.3.1) and ART 4 (Proposition 4.1.1) of that version. The compiler withdrew it on 19 December 2026; the [present sheets](https://ultronozm.github.io/grh-workbook/artin.html) follow a rewriting of the archive's proofs in Lean by L. Sernau ([`lsernau/abc-lean`](https://github.com/lsernau/abc-lean)) and number their parts differently.

<a name="bib-nilsson"></a>

**[18]** W. Nilsson, *A two-window converse for completed Euler products*, v2, 15 December 2026, [certXiv 2612.00103v2](https://certxiv.org/abs/certxiv:2612.00103v2).

<a name="bib-devine"></a>

**[19]** M. Devine, *Deobfuscated Alpöge–Anonymous–Claude Lean arithmetic corpus*, December 2026, [GitHub repository](https://github.com/MichaelDevine/Alpoge-Anonymous-Claude/tree/26fd7862b1ecd6be448033241ad23aad829787b5) (commit `26fd7862b1ecd6be448033241ad23aad829787b5`).

<a name="bib-windows"></a>

**[20]** OpenAI, *The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions*, 14 December 2026, [preprint](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/paper.pdf); Theorem 6.6 is the product formula for windows.

<a name="bib-liuwritten"></a>

**[21]** B. Liu, *On a complete written proof of Artin's holomorphy conjecture and the extended Riemann hypothesis*, v1, 19 December 2026, [Hexagon 2612.04370v1](https://hexagonmath.org/2612.04370v1), 948 pages.

<a name="bib-liuwrittenerh"></a>

**[22]** B. Liu, *On a complete written proof of the Extended Riemann Hypothesis for Dedekind zeta functions*, v1, 19 December 2026, [Hexagon 2612.04369v1](https://hexagonmath.org/2612.04369v1), 1,232 pages.

<a name="bib-oaielliptic"></a>

**[23]** OpenAI, *The Riemann hypothesis for elliptic curves over $\mathbb Q$ and their symmetric powers*, 19 December 2026, [preprint](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf) (`openai/math` commit `25d68c071b4859f800ddbe07a3d51f37830104d2`). Theorems 1.1 and 1.2, Lemma 11.5 and Theorem 11.6.

<a name="bib-oairelease"></a>

**[24]** OpenAI, *The Birch and Swinnerton-Dyer rank conjecture and Tate–Shafarevich groups*, release dated 19 December 2026 in the repository `openai/math` (commit `25d68c071b4859f800ddbe07a3d51f37830104d2`): [entry in the history of the repository](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/history.md) and [scope statement of the Lean formalization](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md). Besides ([23](#bib-oaielliptic)) the release contains the preprints *On the Birch and Swinnerton-Dyer Conjecture for elliptic curves over $\mathbb Q$*, *Finiteness of Tate–Shafarevich groups of abelian varieties over number fields* and *The Tate conjecture for divisors in positive characteristic*.

<a name="bib-rubinstein41"></a>

**[25]** Claude (Opus 5.5), with readings of the Lean source by Codex (Astra 6.3) and Gemini (Neon), under the direction of M. O. Rubinstein, *Forty-one theorems: the object behind them, and the proofs in outline*, draft of 19 December 2026, [PDF](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/forty-one-theorems.pdf) ([page of the draft](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/)). Sections 1–6 and 8–10, and the outlines of statements 1–3 in Section 11, with the inequality (11.2).

<a name="bib-rubinsteincheck"></a>

**[26]** M. O. Rubinstein, *OpenAI ERH Lean Check: an independent check of the Lean proof of the extended Riemann hypothesis in `openai/math`*, report with scripts and logs, last updated 12 December 2026, [web page](https://mrubinst.github.io/openai-erh-lean-check/) (`openai/math` commit `0a7d702ba75db81ba09de7600adeefcd637588c1`).
