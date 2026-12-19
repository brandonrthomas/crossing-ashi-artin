# Filtered-jet comparison with scalar output blocks

**Conditional scalar specialization (SC).** We take OpenAI's *ASHI* Theorem 8.4 (`thm:D`, with Definitions 8.1 and 8.3) and its local comparison and volume rules as an external assumption. Below we state its rank-one, zero-flag specialization (SC) and its substitution into [main paper](unified_artin_proof.md) (2). The intervening reconstruction is a proof sketch of what simplifies in rank one, not a standalone derivation from definitions or a Lean proof. For that sketch we additionally take as input the infrastructure of *ASHI* Sections 4–7 and the calibration, predictor, supply, decoupling, reserve, and error estimates used in Sections 8.3–8.6 (Section 8.2 on short auxiliary rows is bypassed in rank one), in the forms indicated below. Readers assuming (SC) can skip directly to "Substitution in the complementary filtration".

Let $E/\mathbb Q$ be totally imaginary and Galois, $e=[E:\mathbb Q]$, $\mathcal G=\operatorname{Gal}(E/\mathbb Q)$, and $D_E=e^{-1}\log|\operatorname{disc}E|$. Write $n_v=[E_v:\mathbb Q_p]/e$ and $\nu_v=-\log|\cdot|_v$, so $\nu_v(p)=\log p$. Use counting measure on $g\in\mathcal G$ and $dB=du/u$, $dR=du/u^2$ on frequency $u$. Profiles are finite step profiles supported in a compact subinterval of $(0,\infty)$; endpoints do not matter. Write $B(f)=\int f\,dB$, $R(f)=\int f\,dR$. At $v\mid p$, align slots as $(g,p^a u)$ over $1\le u<p$. Set $C_v(f)=\int\sum_{\{\tau,\tau'\}} f_\tau f_{\tau'} c_{\tau,\tau'}\,dR(u)$, where $\tau=(g,a)$, the sum is unordered over distinct slots, and $c_{\tau,\tau'}=p^{-a}\nu_v(\theta_\tau(\xi_{\tau'}))$ is the symmetric contact of the two Fontaine evaluation kernels. Thus on different components it is zero; on a common component it is $p^{-\max(a,a')}(\log p)/e_v$ for $a\ne a'$, and $p^{-a}\nu_v(g(\pi)-g'(\pi))$ for $a=a'$. Here the component is $(g^{-1}v,\mathrm{Fr}^{-a}\bar g)$, $e_v$ is the ramification index, and $\pi$ is a uniformizer at $g^{-1}v$. Put $C=\sum_v n_v C_v$. Let $A_\Gamma$ be the quadratic extension of the joint-window form in ASHI (5.2), with the subtraction $\tfrac12\log(2\pi\exp(1)) R(f^2)$. In reciprocal coordinates $x=1/u$ its same-label and conjugate-label unordered-pair terms have kernels $-1/(2|x-y|)$ and $-1/(2(x+y))$ against $dx\,dy$, averaged at infinity. The unit-height diagonal on $[a,b]$ is $\big[-(\gamma_{\rm E}+\log(2\pi))(b-a)+b\log b-a\log a-(b-a)\log(b-a)\big]/2$. Set

$$
\mathcal W(f)=A_\Gamma(f)+\tfrac12 D_E R(f^2)+B(f)R(f)/e-C(f).
$$

**Theorem (Scalar-block filtered-jet comparison).**

Fix $k,r\ge1$, packet rows $L_i\in E^r$ ($1\le i\le k$), common dyadic shares $c_l=2^{-\lambda_l}$ ($1\le l\le m$, $m\ge2$), $\lambda_l\in\mathbb Z_{\ge1}$, $\sum_l c_l=1$, and indicator leaves $d_{il}$. The orders are $q_i=\sum_l d_{il}$. At each slot the positive-order rows are independent. For each slot choose an ordered-coordinate triangularization: give every new row its last nonzero coordinate $h$ and its positive order, with at most one new row per coordinate. At every level $j\ge1$ the rows of order at least $j$ must be a basis of $V_j=\langle L_i:q_i\ge j\rangle_E$. Let $D$ be the product of their determinants in the packet bases at those levels. All choices are stepwise constant. Let $Q_h$ be the new order on coordinate $h$ (zero if absent), and $\ell_h$ its leading scalar (use $1$ if absent). With Euclidean metrics and zero flag weights, put

$$
D_v(h)=C_v(Q_h)+\sum_{g\in\mathcal G}\int_0^\infty Q_h(g,u)\nu_v(g(\ell_h(g,u)))\,\frac{du}{u^2},
$$

where the aligned contact integral $C_v(Q_h)$ runs over $1\le u<p$ while the leading-scalar and determinant integrals are unaligned over $(g,u)\in\mathcal G\times(0,\infty)$. Then, with $B_h=B(Q_h)$, $R_h=R(Q_h)$, $B_i=B(q_i)$, $R_i=R(q_i)$,

$$
\tag{SC}
\begin{aligned}
\sum_{h,v}n_vD_v(h)\le{}&\sum_h B_h R_h/e+
\sum_i\left(C(q_i)-B_iR_i/e+\sum_l\mathcal W(d_{il})/c_l\right)\\
&+\sum_{g\in\mathcal G}\int_0^\infty\operatorname{avg}\log|D(g,u)|\,\frac{du}{u^2}
+\sum_{i:R_i>0} R_i\operatorname{avg}\log(\sqrt{k}\,\|L_i\|_2).
\end{aligned}
$$

Here $\operatorname{avg}$ averages over the $e$ embeddings. In particular, when every retained and discarded leading scalar is $\pm1$ and every level determinant has $|D|=1$ (as in our application below), there are only the contact, baseline, leaf, and row-norm terms.

### Adelic inputs (sketch of the rank-one simplification)

We record the *ASHI* Sections 4–7 and 8.3–8.6 interface used in this optional sketch, omitting the higher-rank short-row machinery of Section 8.2 (bypassed in rank one) and the symmetric-power stability machinery. In the calibrated systems of *ASHI* Section 7, denote the common cold value by $C(T)$ (as distinct from the profile contact) and the mean warm value at $v$ by $\overline W_v(T)$. These are increments over the background of taps in reported units, normalized by $A b\omega_0$ (number of indices, batch size, output sector mass). The background value is common and linear in its scale. We use domination for integral tests, homogeneity of $C$, convexity, and recession $W_v(\xi+\xi')\le W_v(\xi)+C(\xi')$ for site/top vectors, including denominators. The finite-set product formula (*ASHI* (5.1), `eq:A-PF`) bounds the sum of $n_v(C-\overline W_v)$ by the archimedean changes of cold value plus fees. Mode R for an argument of log size at most $V$ on a relative band $[s,t]$ adds $V/u$ to its top and costs $\omega\log(5)/s$; current marker groups use the joint fee of *ASHI* Theorem 5.1 (`thm:A`), old ones mode M. We use supply by addition, scalar pull (clearing denominators), defect bounds, modularity, reindexing, attachment in either order, the tap bound $\omega t\log|\text{alphabet}|$, and product additivity/decoupling from *ASHI* Sections 4–5 and 7.

For the jet input use ASHI Theorem 6.8 (`thm:B1`): order restriction, floor raising, scalar and additive supply, first layer $=$ ordinary window, and the unramified step from $(g,I,q)$ to $(\phi_vg,pI,1)$ at the same floor and height when the output energy is $\le q\log p$. On a full simple band (log projection bijective modulo the residue period, up to null sets), readings of first layers on lifts of independent first residue digits have summed capacity, even if a lift depends on all digits and at arbitrary bounded energy. All comparisons of a finite list are made at common precision: for order bound $J_0$ and energy bound $N_0\log p$, take $L'\ge J_0+N_0-1$, $m'>L'$ with $p^{m'-L'}\ge N_0$; enlarging admissible precision pulls back the probes.

For the volume input use *ASHI* Definition 6.17 (`def:B6volume`), Lemma 6.18 (`lem:B3`), Lemma 6.19 (`lem:B6cost`), Proposition 6.20 (`prop:B2`), and Theorem 6.21 (`thm:B4`). To record exactly the part needed, in a scalar coordinate with leading $1$ each new kernel is the product of the parameters of all previous layers: after division by the current parameter's previous powers, the remaining product evaluates to a nonzero element of $\mathcal O_{\mathbb C_p}$. Thus imposing the next layer multiplies the kernel generator by the current parameter; its discounted valuation counts one contact with every layer at a different slot already imposed. This proves $D_v(h)=C_v(Q_h)$ for unit leading $1$; row scaling adds the displayed term in $D_v(h)$. An integral level change acts on each graded target by its matrix evaluated by $g$, so its cokernel length changes by the discounted determinant valuation; clear denominators for the general rule. For ordered scalar coordinates with gaps between successive added depths $t_h$ sufficiently large, earlier-coordinate correction images lie in the next diagonal correction image: if its unshifted colength at $u$ is $l_h(u)$, it contains the bracket of energy $u t_h+l_h(u)$ times the target. For integral off-diagonal correction maps the bound $u(t_k-t_h)\ge l_h(u)$ for $k<h$ suffices by successive subtraction. In general, first fix all changes at the finite set of small places, bound the pole loss of the map from earlier block $k$ into target $h$ by $b_{vkh}(u)\ge0$ (including any prior elimination maps), and require $u(t_k-t_h)\ge l_h(u)+b_{vkh}(u)$ for each $k<h$. Since there are finitely many slot patterns, bounded orders, and frequencies bounded away from zero, clearing fixed denominators makes these bounds finite; enlarge all gaps and then $U$ before calibration. (In our application below, all adapted rows are integral with unit pivots.) This gives the block contribution $t_hB_h+D_v(h)$, also at real depths by continuity. The two capacity formulas we use after these colength rules are:

- Jets of order profile $q$ at large depth $H$ have capacity $H B(q)-C_v(q)$. Their meet with the prefix modulo $P_L$ at depth $H$, over the floor, has capacity $R(q)\nu_v(P_L)$ for $H>C_1(1+\nu_v(P_L))$.

- On the tuple $(x,y)$ let $b_{\rm pre}$ be that prefix, $M$ the jets on $x_i$ and $A_0$ the taps on $(x_i-L_i y,y_h)$ with increments $(U,t_h)$ over the floor. Then $\mathbf q=(b_{\rm pre}\vee M)\wedge(b_{\rm pre}\vee A_0)$ has increment of capacity

  $$
  \tag{Portal}
  \Pi_v=\sum_h(t_h B_h+D_v(h))-\sum_{g\in\mathcal G}\int_0^\infty\nu_v(g(D(g,u)))\,\frac{du}{u^2}-\sum_i C_v(q_i)
  $$

  above the prefix and is supplied by the prefix together with the tuple tap modulo $P_Lp^{l_0}$ through increment $U$. Here $l_0$ is fixed independently of $P_L,H$; take the gaps large first, $U$ large next, and $H>C_1(1+\nu_v(P_L))$. The proof of this rule subtracts the conditional jet cost from the full jet cost after pulling to $P_L$ times the tuple. The terms $H\sum B_i$ and $\nu_v(P_L)\sum R_i$ cancel; the remaining graph colength is computed using the level changes and block calculation just described (the difference-form coordinates precede all $y$).

These statements use arbitrary jet orders, not just first layers. No rank-two block is used, but the above-prefix meet is on the whole tuple.

### Short rows on all high bands

Fix a common partition of the support interval $[u_-,u_+]$ for all labels, including all indicator and row-change endpoints. Set $\rho=\exp\delta>1$. On a band $[s,\rho s]$, $s=\rho^n$, call $p$ resonant if $[s/p,\rho s/p]$ is contained in a partition piece (use interiors for values). All resonant primes are large as $s\to\infty$. Exclude beforehand the finitely many primes at which any conjugated coefficient of a lift is nonintegral or any nonzero conjugated leading scalar $\ell_h$ is not a unit, and the ramified primes. At $v\mid p$ resonant and for $\sigma\in\mathcal G$, let $q_v=Q_h(\phi_v^{-1}\sigma,s/p)$, where $\phi_v$ is arithmetic Frobenius. The rank-one lattice is exactly the fractional ideal

$$
\tag{Ideal}
I_{h,\sigma}(s)=\prod_{p\ {\rm resonant}}\prod_{v\mid p}\mathfrak p_v^{-q_v}.
$$

Indeed at resonance $\mathcal O_v+\mathcal O_v p^{-q_v}\sigma(\ell_h) =p^{-q_v}\mathcal O_v$, and the default elsewhere is $\mathcal O_v$. It contains $\mathcal O_E$, not conversely in general. Put $A_s=\sum_{p\ {\rm resonant}}\log p\sum_{v\mid p}n_v q_v$; then $\log\mathrm N(I)=-e A_s$. In $\mathbb C^{e/2}$ with one embedding from each conjugate pair and ordinary Lebesgue measure the covolume is $2^{-e/2}\sqrt{|\operatorname{disc}E|}\mathrm N(I)$. Minkowski's first theorem applied to the product of discs gives $0\ne\chi\in I$ with

$$
\log\|\chi\|_\infty\le -A_s+\frac{1}{e}\log\left(\sqrt{|\operatorname{disc}E|}(2/\pi)^{e/2}\right).
$$

The reverse inequality $\log\|\chi\|_\infty\ge -A_s$ for any nonzero $\chi\in I$ follows from $|N_{E/\mathbb Q}\chi|\ge\mathrm N(I)$. On a piece $[a,b]$ the resonant prime interval is $[\rho s/b,s/a]$. For each Frobenius element the weighted prime sum over that interval is its length divided by $e$, up to $o(s)$: within a class the weights $n_v$ are uniform. Summing and permuting the labels gives

$$
A_s=\frac{s}{e}\sum_{g,[a,b]}Q_h(g,[a,b])(1/a-\rho/b)+o(s)
=s\Delta_h+O(\delta s)+o(s),\qquad \Delta_h=R_h/e.
$$

Here $\delta$ is small enough that all retained prime intervals have positive length; the second error tends to zero relative to $s$ at fixed $\delta$. Thus for any $\eta>0$, first choose $\delta$ small, then on *every* sufficiently high band all $(h,\sigma)$ have a nonzero row with log size $\le s(-\Delta_h+\eta)$. The $O_E(1)$ bound is relative to $-A_s$, not in general to $-s\Delta_h$.

### Two-test neutral substitution

For now suppose the packet rows are integral and span $E^r$. Choose a nonempty finite set of small primes containing those under the supports of all local volumes, contacts and conjugate level determinants, and call the places above them $\mathcal S_0$. Choose decreasing positive increments $t_h$ with all gaps, including the last to zero, greater than $2+2\max\Delta_h$ and large enough for (Portal) at these places. Take $U>t_1+1$ also large for that rule. By ASHI Theorem 7.4 (`thm:C`), take a calibrated system with increment bound $U$, fixed for now at one size parameter $G$ and prefix level $L$. Its base on $X=(x,y)$ includes leaf markers, prefixes at depth $T_P$, and basal literal taps at $d_\alpha$ on primed outputs. The common unimodular priming acts on the index $\alpha$. The scale is $\kappa_0$ at the finite places. Current markers at top $\lambda T_M$ with the background scaled by $\lambda$ supply the jets on $x_i,x'_i$ of order $q_i$ through $\lambda T_M/C_0$, where $C_0=3^{\max\lambda_l}$ and $T_M/C_0>T_P>\max d_\alpha+U$. In both reference tests tap $x'_i-L_i y'$ at $d_\alpha+U$; in $T^0$ tap $y'_h$ at $d_\alpha+t_h$, in $T^-$ at $d_\alpha+t_h-\Delta_h$. There is no place-dependent reference test. For any fixed finite $\mathcal S\supseteq\mathcal S_0$ we prove

$$
\tag{NS}
\sum_{v\in\mathcal S}n_v(C(T^0)-\overline W_v(T^0))
\le C(T^-)-C(T^0)+\mathcal A_\infty,
$$

where $\mathcal A_\infty$ is the joint archimedean fee of the markers on $X$.

Take $0<\eta<1/3$ and fix $\delta<\log 2$ as above with $(1-\rho^{-1})\max_h\Delta_h\le\eta$. Every sufficiently large completely split prime $P$ works: start at $n_0=\lceil\log P/\delta\rceil$ and use $N=\lceil\log P/\delta\rceil$ consecutive bands for all pairs. Their log intervals cover an interval of length $N\delta\ge\log P$, hence the full log circle. Their frequencies are between $P$ and $\rho^2 P^2$. Such primes are unbounded by Chebotarev. For each pair and band, replace the coordinate taps by windows on $\chi\sigma(y'_h)$ at top $d_\alpha+t_h$; keep the common part to get $T^*$. At scale zero multiplying by $\chi$ or its inverse has zero depth shift. At finite scale a coefficient $a$ requires depth $t(u)+\log|a|_v/u$ on its input to supply a window of top $t(u)$ on the product (clip at the available floor when integral). This is scalar pull applied after clearing denominators; in particular a pole requires *more* depth.

At scale zero $T^0$ supplies $T^*$. For the reverse estimate restore one coordinate $y$ at a time at its tap top $t$. Let $b_y$ be its missing increment. Take an independent tile $z$ of the same output type, tapped at zero, with integral-basis coefficients in $\{0,\ldots,P-1\}$. At a place over $P$, its residues at $\sigma^{-1}v$ are $e$ independent digits by CRT. The chosen bands contain the full simple period $[\rho^{n_0},P\rho^{n_0})$ for every $\sigma$, so restrict each list to that period. The first-layer and tile rules at common precision give cost $\omega_0 te\log P$ for the windows on all $\sigma(z)$, even on lifts depending on other digits. Domination on the *integral* tile list gives this lower bound at scale zero; the tap on the whole tile gives the matching upper bound. Dilation only translates the log circle and the reporting factor restores the depth. A tap on $y+z$ at $t$ supplies the tile windows by subtraction of those on $y$. Attach the tile windows first, still in the separate tile factor. Decoupling then bounds the remaining sum-tap cost below by $b_y$. If the integral-basis coordinates of $y$ are bounded by $M_y$, the sum takes at most $(P+2M_y)^e$ values and is tapped at zero. Thus

$$
\omega_0te\log P+b_y\ \le\ \operatorname{cost}(y+z;t)\ \le\ \omega_0te\log(P+2M_y).
$$

The bounds $M_y$ and the list of taps are fixed while $P$ grows. Summing gives $0\le d_P=C(T^0)-C(T^*)=O(P^{-1})$ uniformly in the choice of short scalars.

At infinity a window argument has log size $\le s(-\Delta_h+\eta)+K$ for $K$ fixed at this system. Its mode R shift is $\le-\Delta_h+3\eta$ for $P$ large. So $T^-_\eta$, with $3\eta$ added to its block increments, supplies the modified windows at infinity; the additional fee is $O_\delta(\log P/P)$. At $v\in\mathcal S$ all short scalars are locally integral for $P$ large, so $\overline W_v(T^*)\le\overline W_v(T^0)$.

Include also the places over resonant primes of the selected bands. At such a place $v\mid p$ set $z_p=m\log p/(p u_-)<1$, where $m$ is the number of leaves. Scale all test sites and tops, including the background, by $z_p$ without changing frequencies. On a resonant band for $(h,\sigma)$ use the lower interval $I=[s/p,\rho s/p]$ and $g=\phi_v^{-1}\sigma$. If $q=Q_h(g,I)>0$, its new row of order $q$ is $\ell_h y'_h+\sum_{k<h}r_k y'_k$ and is a combination of packet rows of orders $\ge q$. The scaled markers supply those orders on $x'_i$; subtract the scaled differences and earlier coordinates, using their depth advantage $\ge z_p$, to get order $q$ on $\ell_h y'_h$ at floor $a=z_p(d_\alpha+t_h)$ through $a+z_p$. Raise the floor using the tap on $y'_h$. The height $H(u)=q\log p/u\le z_p$ on $u\in pI$ has upper-band energy $q\log p$. The jet rule transports this height from $I$ to an order-one window on $\sigma(\ell_h y'_h)$ on $pI$; the floor tap includes the below-floor part. This supplies the pole generator $p^{-q}\sigma(\ell_h)$. Indeed the scaled coordinate window needed before pulling by $p^{-q}$ has top $a+H(u)$. The remaining coefficient is integral at $v$ by (Ideal) and unitness of the leading scalar. At $q=0$ or off resonance plain integral supply suffices. All row and jet operations can use one sufficiently fine quotient, prime to any fixed row denominators in its $p$-part. This proves supply of $z_pT^*$ by $z_pT^0$. Recession and domination of the latter integral test yield

$$
\overline W_v(T^*)\le z_p C(T^0)+(1-z_p)C(T^*)=C(T^*)+z_p d_P .
$$

The union of resonant prime intervals is contained in $[P/u_+,\rho^2P^2/u_-]$, so $\sum_{p}z_p=O(\log P)$ by the full-group prime estimate. Their total negative loss is $O(d_P\log P)$. Apply the product formula to $T^*$, including these places and $\mathcal S$. Let $P\to\infty$ with the system, $\eta,\delta$ fixed; then let $\eta\downarrow0$ using the tap bound on the fixed alphabets for the extra depth of $T^-_\eta$. This proves (NS).

### Calibration and the finite overlap

Use $T_P=G^{250}$, $T_M=G^{300}$, $d_\alpha=G^6+O(G)$ and prefix levels $1\le L\le G^{40}$ with $P_L=(\prod_{p\in\mathcal P}p)^L$, where $\mathcal P$ is the fixed small prime set. Average in $L$ and then let $G\to\infty$. The difference taps give the dual graph norm $\big(\|y\|_2^2+\sum_i \exp(-2B_i/e)|L_i y|^2\big)^{1/2}$, since the dual norm of $(x,y)$ restricts to the graph $x_i=L_i y$. Write $g_h$ for the mean log coordinate length in the successive scalar quotients of the dual row metric. For the prefix space $H_h$ of the first $h$ coordinates,

$$
\tag{Prefix}
Q_h=\sum_{j\ge1}\big(\dim(V_j\cap H_h)-\dim(V_j\cap H_{h-1})\big),\qquad
\sum_h Q_h=\sum_i q_i.
$$

In fact the last leading coordinate of any nonzero combination cannot cancel; this proves the dimension identity at each level and the second identity follows by telescoping. Thus the pivot deduction of calibration on $y_h$ is $B_h$. The pure-test predictor gives the coefficient $e(\bar W-\log P_L)+e g_h-B_h$ per unit depth of $y_h$. The depth reduction in (NS) therefore costs

$$
-(\bar W-\langle\log P_L\rangle)R_*+\sum_h\Delta_h(B_h-e g_h)+o(1),
\qquad R_*=\sum_i R_i=e\sum_h\Delta_h .
$$

For the markers, at leaf $l$ of $x_i$ the nominal band dilates by $c_l$ and the reciprocal mass and archimedean kernel scale by $c_l^{-1}$. Apply the joint fee using the calibrated bound $\log Y\le c_l W_\alpha+(\ell_{\alpha l}+B(d_{il}))/e +D_E/2-\frac12\log(2\pi\exp(1))+o(1)$ on log RMS. Enlargements and sector mass ratios differ negligibly from the nominal ones even times $O(G^{100})$; old markers' own fees are $o(1)$ because their relative frequencies exceed $e^G$ and their lengths are bounded below. The joint fee is bounded by

$$
\mathcal A_\infty\le\bar W R_*+
\sum_{il}\big(\mathcal W(d_{il})+C(d_{il})+R(d_{il})\bar\ell_l/e\big)/c_l+o(1),
$$

where $\bar\ell_l$ averages the old log lengths. In particular the width $\bar W$ cancels. It remains to recover the three terms

$$
\mathcal B_L=R_*\log P_L+\sum_{il}\big(C(d_{il})+R(d_{il})\bar\ell_l/e\big)/c_l .
$$

Here are the finite-side estimates, including which calibration properties they use. To use reduced marker and prefix tops $m_*,t_*$, set $\lambda=\max(m_*/T_M,t_*/T_P)$ and scale the background by $\lambda$. If $Y_*$ is this reduced prior and $\mathcal A_*$ its sum of capacities, then $C(Y)-\overline W_v(Y)\ge\mathcal A_*-\overline W_v(Y_*)-\lambda G^{110}$. Indeed recession and convexity applied to $Y-Y_*=(1-\lambda)Y+\lambda(Y-Y_*/\lambda)$ reduce this to bounding the cold cost of $Y-Y_*/\lambda$. Its background is at zero. Its prior costs at most full prior capacity minus $\mathcal A_*/\lambda$, while the other taps are supplied by tapping all outputs to $2G^6$ at cost $O(G^{106})$. Calibration of the full prior and product additivity give the lower bound by its full capacity up to negligible error. This proves the reduced-depth estimate.

At large primes where a current leaf band meets an old band after multiplying by $p$, use only $m_*=K_0\log p/p$, $t_*=0$, where $K_0$ bounds reciprocal current frequencies. The first-layer step at unramified $v$ gives old-window overlap of height $\log p/(pt)$ from the current window at $t$ with label $\phi_v^{-1}\sigma$. This saves $(\log p/p)\int\mathbf1_{D'}(pt)\,dt/t^2$ for old band $D'$ of label $\sigma$, integrated over the relevant current band. By effective Chebotarev for the fixed field $E$, with partial summation on the indicated intervals above $\exp(G-O(1))$, class uniformity gives the single-element place-weighted estimate

$$
\sum_{p\in D'/t}\frac{\log p}{p}\sum_{v\mid p}n_v\mathbf1_{\phi_v=\sigma g^{-1}}
=\frac{\operatorname{length}_{\log}(D')}{e}+O_E(\exp(-c\sqrt G)),
$$

where any exceptional real zero for the fixed field $E$ contributes exponentially little in $G$ (no uniformity in $E$ is asserted). Summing gives the old-length term in $\mathcal B_L$ up to $o(1)$. The reduced-depth error sums to $o(1)$: $\lambda G^{110}$ is at most $K_0G^{-190}\log p/p$, and there are $O(G)$ old band types of polylog length.

At a small place use the mixed test $Y$ which applies the same literal rows of $T^0$ to $X'+Z'$ over the two calibrated bases $T_X,T_Z$, where $Z$ is independent reserve. Split the loss as

$$
C(T^0)-\overline W_v(T^0)=
(C(Y)-\overline W_v(Y))+
(\overline W_v(Y)-\overline W_v(T^0)-C(T_Z))-
(C(Y)-C(T^0)-C(T_Z)).
$$

For the first bracket take $t_*=G^{60}$, $m_*=C_0t_*$ in the reduced-depth estimate. Read current leaves first: their join saves $C_v(d_{il})/c_l$ (relative scale $c_l$), and margins cost at most their own capacities. These markers supply the whole packet jets through $t_*$. Their meet with the prefix has capacity $R_i\nu_v(P_L)$ by the scalar self-overlap rule, now that $t_*\gg 1+\nu_v(P_L)$. Read the other prior items at most at capacity. This gives the first bracket $\ge\sum_{il}C_v(d_{il})/c_l+R_*\nu_v(P_L)-o(1)$.

For the second bracket use (Portal) at floor $d_\alpha$ with $H=T_P-d_\alpha$. The base on $X'$ supplies $b_{\rm pre}\vee M$ and the mixed test supplies $b_{\rm pre}\vee A_0$ on $X'+Z'$. Hence the common probe is supplied on $Z'$ by subtraction. It lies between the ordinary prefix and its extension to $P_{L+a_0}$ through $T_P$ for fixed $a_0\ge l_0$. Attach it first in the $Z$ factor and then use decoupling for the mixed rows. Its increment is at least $\Pi_v$ minus the shortfall of the entire prefix extension: the remaining extension can be attached at no more than its remaining capacity. The reserve assertions of calibration give $o(1)$ for this shortfall in $L$-average and replace $\overline W_v(T_Z)$ by $C(T_Z)$ up to $o(1)$. The common probe may be chosen in each limit system before taking means. Thus this bracket is $\ge\Pi_v-o(1)$ in average. The last bracket is $\sum_h t_hB_h+o(1)$ in average: the pure and mixed predictors have the same (unimodular) matrix $(x_i-L_i y,y_h)$, and only the pure test has pivot deductions. Consequently the $t_h B_h$ parts of $\Pi_v$ cancel.

Sum over small places and add the large old-band estimate. The arithmetic product formula gives $\sum_v n_v\nu_v(P_L)=\log P_L$ and $\sum_v n_v\nu_v(g(D(g,u)))=\operatorname{avg}\log|D(g,u)|$ at each unaligned slot $(g,u)$, with both finite sums supported on the small places. In (NS) take $\mathcal S$ to be the small and the finitely many old-band places at fixed $G$. Cancel $\langle\mathcal B_L\rangle$ and let $G\to\infty$. The resulting graph-metric bound is (SC) with baseline $\sum_h\Delta_h(B_h-e g_h)$, without $-\sum_i B_iR_i/e$ and without the row-norm sum.

### Prescribing the Euclidean metric

First replace all zero-mass rows by zero, since they never enter an active basis, retaining the original $k$ in the norm cost. For each positive-mass packet at embedding $\iota$ put $t_{i,\iota}=(\sqrt k\,\|\iota(L_i)\|_2)^{-1}$, and take $a_i\in E^\times$ with $a_i L_i$ integral and $\iota(a_i)=\exp(H+B_i/e)t_{i,\iota}+O(1)$ at every embedding as $H\to\infty$. Such simultaneous rounding is possible in an integral multiple of the embedded integer lattice. Since $\sum_i t_{i,\iota}^2|\iota(L_i)y|^2\le\|y\|_2^2$, round $e^H$ times a square root of the positive semidefinite residual form entrywise, respecting conjugation. Adjoin its integral rows and the coordinate rows with unmarked leaves, to ensure spanning. For fixed $H$ use the graph-metric inequality on these integral packets. The graph norm on columns scales by $\exp H$, so $e^{-H}\|\cdot\|_{*,H}$ tends to the desired dual column norm; by duality, $e^{H}$ times the corresponding row norm tends to the desired Euclidean row norm. The same triangularized rows are used: scaling does not change $V_j$ or the local leading rows. The new determinant is $D\prod_i a_i^{-q_i}$, so the determinant term changes by $-H R_*-\sum_i B_iR_i/e-\sum_iR_i\operatorname{avg}\log t_i+o(1)$. Because $g_h$ is the mean log coordinate length in the quotient row metric (scaling by $e^{-H}$), continuity of Gram determinants gives $g_h=-H+o(1)$; the graph baseline change $H R_*+o(1)$ cancels the large determinant term. Taking $H\to\infty$ proves (SC). This limit is needed even when the prescribed metrics are Euclidean, because calibration first gives a graph metric. No finite flag, direction mass or metric comparison on a probe line enters this argument.

## Substitution in the complementary filtration

Assuming the list is nonempty (the empty list is vacuous), index the $M\ge1$ labeled intervals *after lifting* to $E$ by $i$. On each interval write $S_i$ for its indicator and $A_i=e^{t_i}$ for its lower frequency. With log width $\beta_i\le1/8$ the all-label carry is

$$
D_i(x)=\mathbf 1_{x<X}\big(\lfloor x/A_i\rfloor
-\lfloor e^{-\beta_i}x/A_i\rfloor
-\lfloor (1-e^{-\beta_i})x/A_i\rfloor\big),\qquad X>2\max_i A_i .
$$

It is binary and equals one on the marked band. Fix a positive integer $J\ge1$, a common positive height cap $H$, and a sufficiently large positive integer $n$ so that the dyadic leaf count satisfies $nH\le Z<2nH$ with $Z\ge2$. Use $w_i=\lfloor n h_i\rfloor$, $a_{ij}$ for the rounded linear principal descent from $Z$ to $w_i$ in $J$ steps, and $b_j$ for the common complementary descent from $Z$ to zero. Set

$$
P_i=\sum_{j=1}^J a_{ij}(a_{i,j-1}-a_{ij}),\qquad
Q_*=\sum_{j=1}^J b_{j-1}(b_{j-1}-b_j).
$$

Use $Q_*$ independent principal copies, each containing all $M$ chains, and $P_i$ complementary copies for interval $i$. The following is a fixed integral matrix describing all packet rows. In each principal copy take input row-coordinate variables $v_{ij}$, $0\le j\le J$, and define

$$
u_i=v_{i0},\quad z_{ij}=v_{ij}-v_{i0},\quad c_1=u_1,\quad
c_i=u_i-c_{i-1}\ (i\ge2),\quad m_i=c_{i-1}\ (i\ge2).
$$

The ordered output columns are $(m_2,\ldots,m_M,c_M,(z_{iJ},\ldots,z_{i1})_{i=1}^M)$, all scalar. In a complementary copy use just $(u_i,z'_{iJ},\ldots,z'_{i1})$ with the same chain map. List all principal copies first, then complementary copies by $i$ and copy number. Take $L$ as the direct sum of these maps on row coordinates: its rows are the values on the input unit rows in lexicographic order. Explicitly, a principal row $(i,j>0)$ is the coordinate row at $z_{ij}$; row $(i,0)$ has $-1$ in its $J$ residue columns, $(-1)^{t-1-i}$ in each $m_t$ with $t\ge i+1$, and $(-1)^{M-i}$ at $c_M$, with all other entries zero. For a complementary first row the nonzero entries are $1$ at $u_i$ and $-1$ in its residue columns. Recovery of $c_{i-1}$ from $m_i$, $u_i$ from $c_i+c_{i-1}$ (take $c_0=0$), and $v_{ij}$ from $z_{ij}+u_i$ gives an integral inverse. Thus $r=k_*=(J+1)(M Q_*+\sum_i P_i)$ and even the full packet list is independent. Order-zero coordinates are allowed.

Use $Z$ leaves of share $1/Z$. The first input of a principal chain has order $Z S_i$; that of a complementary chain has $Z(D_i-S_i)$. The other input orders are $a_{ij}D_i$ or $b_jD_i$, by marking that many leaves with $D_i$. For a chain with original slot orders $\omega_0,\ldots,\omega_J$, if $\omega_0=0$, use $L_{ij}$ on its own residue with order $\omega_j$ whenever positive. Otherwise $\omega_0\ge\cdots\ge\omega_J$. Put $U_j=\sum_{t=0}^jL_{it}$ and use $-U_{j-1}$ on residue $j$ with order $\omega_{j-1}$ when positive. The final minimum has order $\omega_J$, using $U_J$ if positive. In a principal copy at most one such minimum is active at a slot, by disjointness. Give $(-1)^{M-i}U_J$ to $c_M$; its leading restriction is $1$, and the $m_i$ have order zero. In complementary copies the final minimum is always zero. Every residue leading restriction is $1$ and all nonleading terms are earlier in the given order. In particular the retained column (one per principal copy) must precede the chain maxima, not follow them. At every level of a chain with $\omega_0>0$ the old rows are an initial segment $0,\ldots,j$. Up to sign and permutation the new rows are its cumulative sums $U_0,\ldots,U_j$. The coefficient matrix is triangular with unit diagonal. If $\omega_0=0$ it is the identity. Combining the components and the disjoint merges uses only signs/permutations of these same lifts. This proves every $V_j$ identity and $|D|=1$, without invoking Lemma 9.10.

Let $q=\sum_i w_i S_i$. First apply the scalar comparison (SC) on all coordinates. Delete only the designated identically zero merge minima and identically zero complementary terminals, since their contact, baseline, squared mass, archimedean form, and energy all vanish. In the reindexed comparison below, $z$ ranges over exactly one residue per step per chain (including a step residue even if it happens to vanish). This deletion precedes the arbitrary-test-function reindexing of `replicated_comparison` in `Stage3fScalarBlockPresentation.lean`; the row count $k_*$ in the norm bill $\mathcal M$ is unchanged. With $p_i$ now denoting all packet orders, subtract $\sum_z C(z)$ from (SC). The scalar version of [main paper](unified_artin_proof.md) (2) is

$$
\tag{2-scalar}
\begin{aligned}
Q_* C(q)\le{}&Q_* B(q)R(q)/e
+\tfrac12 D_E\Big(\sum_i R(p_i^2)-\sum_z R(z^2)\Big)
+\sum_i A_\Gamma(p_i)-\sum_z A_\Gamma(z)\\
&+\sum_i\operatorname{Disp}(p_i)+\sum_z\mathcal W(z)+\mathcal M,\qquad
\operatorname{Disp}(p_i)=\sum_l\mathcal W(d_{il})/c_l-\mathcal W(p_i),
\end{aligned}
$$

with $\mathcal M$ the row-norm sum in (SC). The baseline has one term *per copy*. Merging the copies into one scalar column would violate the level condition wherever $q>0$ (and using their sum in the baseline would insert an extra factor $Q_*$).

For an interval suppress $i$ and put $d_j=a_{j-1}-a_j$, $e_j=b_{j-1}-b_j$ and $H_X=\langle D,S\rangle_{\mathcal W}$. The two residues are $a_jD+d_j S$ and $b_{j-1}D-e_j S$. The total residue-plus-dispersion terms at step $j$ are respectively

$$
Za_j\mathcal W(D)+2a_jd_j H_X+d_j^2\mathcal W(S),\qquad
[b_j(Z-b_j)+b_{j-1}^2]\mathcal W(D)-2b_{j-1}e_j H_X+e_j^2\mathcal W(S).
$$

The initial full packets have zero dispersion. Hence the mixed coefficient is $2(Q_*P_i-P_iQ_*)=0$ at finite cutoff. Since $0\le P_i\le Q_*$, $Z^2/2\le Q_*\le Z^2$ by telescoping squares, and $d_j,e_j\le1+Z/J$, the bill per principal copy is at most $4JZ^2|\mathcal W(D)|+2J(1+Z/J)^2|\mathcal W(S)|$, matching [main paper](unified_artin_proof.md) (3). No cutoff-dependent mixed estimate is used.

Write $s_0=[E:L]$ for the overfield degree (the main paper's $s$) and divide by $s_0 n^2Q_*$. The sum of row masses is $O_{\mathrm{list},J}(Q_*Z)$ uniformly in the carry cutoff. All row norms are at most $\sqrt{M+J}$ and $k_*=O_{\mathrm{list},J}(Q_*)$; thus $\mathcal M/(s_0 n^2Q_*)=O_{\mathrm{list},J}((1+\log n)/n)$. The leading normalized price is $B(q)R(q)/(e s_0 n^2)=R(F_n)$ for the rounded half-density $F_n$, since $B(q)=s_0nM_0(F_n)$, $R(q)=s_0nM_-(F_n)$ and $e=s_0[L:\mathbb Q]$. The normalized read is $C(q)/(s_0n^2)\ge\mathcal P(F_n)$ by the unchanged labeled contact calculation (including ramified descent). Compared with the historical Stage-3d paired formulation, $q'$ had the same $B,R,C$ and each duplicated chain the same energy. Its baseline was $B(q+q')R(q+q')/(2e)=2B(q)R(q)/e$. Thus all terms except $\mathcal M$ agree exactly after dividing respectively by $s_0 n^2Q_*$ and $2s_0 n^2Q_*$. With the norm convention in [main paper](unified_artin_proof.md) (2), the paired norm term before division is $2\mathcal M+(\log 2)\sum_i R(p_i)$. One can pad with unmarked packets to the old row count if literal equality of the finite norm term is desired.

Telescope the $A_\Gamma$ terms *before* merging, leaving $w_i^2 A_\Gamma(S_i)$ and comparison costs. Each comparison preserves squares on slots. With negative pair coefficient $-\kappa$ its archimedean cost on oppositely ordered values is $\kappa\,(\text{first gap})(\text{second gap})$. Here only $S_i$ against $D_i-S_i$ contributes, with products $a_{ij}d_j$ and $b_j e_j$ (not $b_{j-1}e_j$). Their coefficient per principal copy is $\le2Z^2$. If an interval starts at $A=e^{t_i}$ with log width $\beta_i\le1/8$, put $d=1-e^{-\beta_i}$. The carry on its marked label vanishes off $S_i$ below $2A$; conjugate labels in the first band cost $O(\beta_i^2/A)$. Above $2A$ the kernels in frequency against $dB\,dB'$ are $O(1/y)$ and the carry's reciprocal mass is bounded by $(d/A)(1+\sum_{2\le m\le 1/d}1/m)$: below $A/d$ use its bands $[mA,mAe^{\beta_i})$, and above it use the crude tail. Multiplying by $B(S_i)=\beta_i$ gives $O(A^{-1}\beta_i^2\log(2/\beta_i))$. The diagonal and discriminant self term is $O_E(A^{-1}\beta_i\log(2/\beta_i))$. Take the carry cutoff to infinity for fixed $n,J$ using the unshifted scalar self-energy limit, then $n\to\infty$ for fixed $J$, then $J\to\infty$. The $\mathcal W(S)$ term of [main paper](unified_artin_proof.md) (3) is $O_{\mathrm{list}}(H^2/J)$ in the middle limit. Thus [main paper](unified_artin_proof.md) (4) is unchanged:

$$
\mathcal P(F)-R(F)\le C_E\sum_i e^{-t_i}
(h_i^2\beta_i+H^2\beta_i^2)\log(2/\beta_i).
$$

The independent labeled-cell BV reduction uses only this bound: disjoint cells preserve the delayed products in expectation, and coinciding labeled cells contribute only the small baseline covariance. Thus [main paper](unified_artin_proof.md) (1) is unchanged; the analytic consequences in [main paper](unified_artin_proof.md) (5)–(12) do not use a companion row or block.
