# Sharpening the All-Coupling 3D $U(1)$ Wilson String-Tension Bound and Closing the Section-5 Peierls Multiplier to $m = 3/2$ ($K_* = 14.60$)

**Target Problem:** `PC-141` (`PC-000141`, *Yang–Mills existence and mass gap*) — Roadmap Node `YM-B18` (*3D $U(1)$ Wilson-action confinement at every coupling*)  
**Author:** Bo Chen (University of Hong Kong)

---

## 1. Executive Summary and Relation to Prior Work

Compact three-dimensional $U(1)$ lattice gauge theory on $\mathbb{Z}^3$ with the pure Wilson action
$$S_\Lambda(\theta) = -\beta \sum_{p \in \Lambda_2} \cos \theta_p, \qquad \beta > 0,$$
exhibits linear quark confinement at every bare coupling $\beta > 0$. Polyakov [1, 2] identified the physical mechanism via dual monopole-gas screening, and Göpfert and Mack [3] proved an area law at sufficiently large coupling $\beta \ge \beta_0$ for the Villain (periodic Gaussian) action and for modified Villain-type actions. Extending rigorous confinement to the unmodified pure Wilson action at every $\beta > 0$ remained open because the Wilson weight $e^{\beta \cos \theta}$ is neither a single Villain weight nor a mixture of Villain weights with bounded couplings [4, Appendix E].

In November 2026, Tejasvi Singh Tomar [4, 5, 6] established the first unconditional all-coupling area law for the pure 3D $U(1)$ Wilson action (recorded on Physics Commons in Issue `#4338`). Tomar represented the single-plaquette Wilson weight at any coupling $\beta > 0$ as an integral mixture of Villain weights mixed with a flat removed-plaquette defect term of weight $\delta(K, \beta) \in [0, 1)$ at Villain scale $\tau = K \beta$:
$$\frac{e^{\beta \cos\theta}}{I_0(\beta)} = \int_{(0, \tau]} \frac{\tilde{v}_t(\theta)}{\tilde{v}_t(0)}\,\omega(dt) + \delta(K, \beta), \qquad \tau = K \beta.$$
Conditioning on the random set $D \subseteq \Lambda_2$ of defect plaquettes and applying Ginibre's correlation inequality [7, 8] reduces the Wilson loop expectation $\langle \cos \theta_C \rangle^W_{\Lambda, \beta}$ to a Bernoulli expectation over $D \sim \mathrm{Bernoulli}(\delta)^{\otimes \Lambda_2}$ of a Villain expectation with frozen/removed plaquettes on $D$. By combining a regularized min-cut contour expansion across defect clusters (Section 5 of [4]) with a regularized Göpfert–Mack normal-form expansion on perforated coarse complexes, Tomar proved:

1. **All-coupling area law** (`U1.AreaLaw`): there exists an absolute perimeter constant $c > 0$ such that for every $\beta > 0$, there exist $\sigma(\beta) > 0$ and $R_1(\beta) \in \mathbb{N}$ satisfying
   $$\langle \cos \theta_C \rangle^W_{\Lambda, \beta} \le \exp\bigl(-\sigma(\beta) R T + c(R + T)\bigr)$$
   for every coordinate-plane rectangle $C$ of side lengths $R, T \ge R_1(\beta)$ and every finite box $\Lambda \supseteq C$ with free boundary conditions.
2. **Explicit weak-coupling string tension** (`U1.AreaLawExplicit`): for every $K > K_*$ with **$K_* = 377.38$**, there exists $\beta_0(K) > 0$ such that for all $\beta \ge \beta_0(K)$,
   $$\sigma(\beta) \ge 1.35 \times 10^{-4} \, c_g c_L \, (K \beta)^{-1/2} \exp\bigl(-2.49436 \, K \beta\bigr), \qquad (c_g, c_L) = \Bigl(\frac{1}{4},\, 1.6 \times 10^{-19}\Bigr),$$
   while for $0 < \beta < \beta_0(K)$ the area law holds by Ginibre monotonicity with $\sigma(\beta) = \sigma(\beta_0(K))$ and $R_1(\beta) = R_1(\beta_0(K))$.

### The Section-5 Peierls Multiplier Bottleneck (`m = 6`, `K_* = 377.38`)

As documented in Tomar's dependency map (`U1/Interfaces.lean:44` in [6]) and independently analyzed in Physics Commons Issue `#7343`, the threshold $K > K_*$ enters the entire proof **exclusively** through the Section-5 Peierls smallness condition (`Lemma 5.12` / TeX `Lemma 5.16` in [4]). Specifically:

- The screened mass $\tilde{m}(\tau)$ on $\mathbb{Z}^3$ satisfies $\tilde{m}(\tau) \ge m_D(\tau)/2$, where the 3D Debye mass is
  $$m_D(\tau) = \sqrt{8 \pi^2 \tau}\,\exp\bigl(-\pi^2 v_{\mathrm{Cb}}(0) \tau\bigr), \qquad \pi^2 v_{\mathrm{Cb}}(0) = 2.4943550873\ldots < 2.49436.$$
- In Section 5 of [4], the defect set $D \subseteq \Lambda_2$ is coarsened to marked coarse sites $\mathbb{M}(D)$ on a coarse grid of side length $L_c \asymp \tilde{m}^{-1}$. Coarse components $P \in \mathrm{parts}(\mathbb{M}(D), r')$ are formed at coarse linkage radius $r' = 2 R_* + 2 = \tilde{O}(\tilde{m}^{-1})$ and rooted in neighborhoods $N_\rho$ of volume $V = (2 R' + 4 L_c + 1)^3 = \tilde{O}(\tilde{m}^{-3})$.
- Tomar's Peierls bound (`U1.MinCut.peierls_parts` in `U1/MinCut/Peierls.lean`) sets
  $$\varepsilon_{\mathrm{Tomar}} = 8 e \, V \, (2 r' + 1)^3 \, q_m, \qquad q_m = 3(\bar{r}_0 + 1)^3 \delta^{1/2}.$$
  Because $V \asymp \tilde{m}^{-3}$ and $(2 r' + 1)^3 \asymp \tilde{m}^{-3}$ are **multiplied together** and $q_m$ takes only the **half-power** $\delta^{1/2}$, the rate scales as
  $$\varepsilon_{\mathrm{Tomar}} = \tilde{O}(\tilde{m}^{-6} \delta^{1/2}).$$
  Requiring $\varepsilon_{\mathrm{Tomar}} \to 0$ as $\beta \to \infty$ forces $\delta^{1/2} \ll \tilde{m}^6$, i.e., $\frac{1}{2K} c_\delta^{\mathrm{sp}}(K) > 6 \pi^2 v_{\mathrm{Cb}}(0) \approx 14.96613$, which forces **$K_* = 377.38$** ($K_*^{\mathrm{root}} \approx 377.3635$).

Physics Commons Issue `#7343` identified this $m = 6$ exponent and the resulting intermediate-coupling floor as the central open bottleneck of `YM-B18`, proved a separate strong-coupling cluster-expansion threshold $\beta_{\mathrm{sc}} = 0.0424$, and left reducing $m = 6$ toward the physical 3D Debye-volume defect percolation threshold $\delta \tilde{m}^{-3} \ll 1$ ($m = 3/2$) and providing a Lean 4 formalization as open problems.

### Main Contributions of This Work

We resolve this Section-5 Peierls bottleneck completely, both analytically and with a self-contained, zero-`sorry`, zero-`native_decide` Lean 4.35.0 formalization (`YMB18.lean`) paired with an exact rational Python standard-library verifier (`verify_ymb18.py`):

1. **Theorem 1 (`peierls_parts_max`, $m = 6 \to 3$, $K_* = 377.38 \to 53.76$):** In the animal generating-function bound over disjoint connected components meeting $\bigcup_{\rho \in I} N_\rho$, choosing the generating weight $x = 1 / (2 \max(2V, e d))$ instead of $x = 1 / (8 e V d)$ decouples the root neighborhood volume $V$ from the animal step degree $d$ while preserving the exact prefactor $2^{|I|}$. The drop-in Peierls rate becomes $\varepsilon_{\max} = 2 \max(2V, e d) q \le \frac{1}{2} \varepsilon_{\mathrm{Tomar}}$, halving the spatial exponent from $\tilde{m}^{-6}$ to $\tilde{m}^{-3}$ against $\delta^{1/2}$ ($3 \pi^2 v_{\mathrm{Cb}}(0) < 7.4831$) and lowering $K_*$ from $377.38$ to **$53.76$** ($K_*^{\mathrm{root}} \in [53.7562, 53.7565]$).
2. **Theorem 2 (`peierls_parts_plaquette`, $m = 3 \to 3/2$, $K_* = 53.76 \to 14.60$):** Every fine plaquette $p \in \mathbb{Z}^3_2$ bounds at most two fine 3-cubes ($p.1 - e_{p.2}$ and $p.1$), so the coarse-to-fine face incidence map `faces u` has fiber multiplicity $\mu_{\max} \le 2$ (`card_sites_of_common_plaq_le_two`) and coarse overlap $\ell^\infty$-distance $r_{\mathrm{ov}} = 1$ (`distInf_le_one_of_common_plaq`). Since $r' = 2 R_* + 2 \ge 2 \ge 1$, projecting each coarse $r'$-component $P \in \mathrm{parts}(\mathrm{marks}(D), r')$ onto a set $F_P \subseteq D$ of chosen witness fine plaquettes produces **pairwise disjoint** connected subsets $F_P \cap F_{P'} = \varnothing$ (`projPart_disjoint_of_ne`) satisfying $|P| \le 2 |F_P|$ (`card_part_le_two_mul_projPart`) on a fine-plaquette graph of degree at most $2 F_{\max} (2 r' + 1)^3$ (`plaqGraph_degree_le`), where $F_{\max} = 3(\bar{r}_0 + 1)^3 = 24$ at $r_0 = 1$ is independent of $\tilde{m}$. Because $F_P \subseteq D$ consists of pairwise distinct fine plaquettes, its exact Bernoulli probability is $\delta^{|F_P|}$ ($\delta^1$ rather than Cauchy–Schwarz $\delta^{1/2}$). Applying Theorem 1 at threshold $u_0 / 2$ yields the drop-in Peierls rate
   $$\varepsilon_{\mathrm{sharp}} = \sqrt{4 F_{\max} \max\bigl(V,\, e(2 r' + 1)^3\bigr)} \cdot \delta^{1/2} = \tilde{O}(\tilde{m}^{-3/2} \delta^{1/2}),$$
   reaching the exact physical 3D Debye-volume threshold $\delta \tilde{m}^{-3} = 1$ ($\frac{3}{2} \pi^2 v_{\mathrm{Cb}}(0) < 3.7416$) and collapsing $K_*$ to **$14.60$** ($K_*^{\mathrm{root}} \in [14.5902, 14.5905]$, an exact reduction factor of $377.38 / 14.60 = 18869 / 730 > 25.8479\times$).
3. **Theorems 3–5 (Certified Saddle Calculus, Asymptotics, and All-Coupling Consequences):** We formalize the exact saddle bijection $K(t) = e^t / (2t)$ on $(1, \infty)$, prove strict monotonicity of $F_{\mathrm{sp}}(t)$ and $G_{\mathrm{sp}}(t)$, certify all three root brackets and threshold margins via degree-18 rational Taylor enclosures, prove $\log \varepsilon_{\mathrm{sharp}} \to -\infty$ and $\eta_T^{\mathrm{sharp}} \to 0$ as $\beta \to \infty$ for every $K > 14.60$, prove that the explicit weak-coupling string-tension lower bound improves by a factor exceeding **$5 \exp(904.9039 \beta)$** for all $\beta > 0$, and certify a **$> 261\times$** reduction in the intermediate-coupling binding scale $\tau_{\mathrm{bind}}$ ($K = 30$ vs $K = 378$, and **$> 1514\times$** at fixed $K = 378$).

---

## 2. Preliminaries: Finite Bernoulli Expectations and Greedy Port-Code Animals

Let $S_{\mathrm{all}}$ be a finite set of fine plaquettes and let $\delta \in [0, 1]$. For any observable $f : \mathcal{P}(S_{\mathrm{all}}) \to \mathbb{R}$, the finite product $\mathrm{Bernoulli}(\delta)$ expectation is
$$\mathbb{E}_\delta[f] := \mathrm{berAvg}(\delta, S_{\mathrm{all}}, f) = \sum_{D \subseteq S_{\mathrm{all}}} \delta^{|D|} (1 - \delta)^{|S_{\mathrm{all}}| - |D|} f(D).$$
By induction on $S_{\mathrm{all}}$ (`berAvg_const`, `berAvg_subset_indicator`, `berAvg_subset_le`), $\mathbb{E}_\delta[1] = 1$, $\mathbb{E}_\delta$ is monotone and subadditive on finite sums, and for every finite set $W$ (not even assumed a subset of $S_{\mathrm{all}}$, provided $\delta \ge 0$),
$$\mathbb{P}_\delta(W \subseteq D \text{ for } D \subseteq S_{\mathrm{all}}) = \begin{cases} \delta^{|W|} & \text{if } W \subseteq S_{\mathrm{all}}, \\ 0 & \text{otherwise} \end{cases} \;\le\; \delta^{|W|}.$$

### Lemma 2.1 (Bounded-Degree Connected Subgraph Count — `animal_count_le`)

Let $G = (V_G, E_G)$ be a locally finite simple graph of maximum vertex degree $\deg_G(x) \le D$ with $D \ge 1$. For any finite ambient set $U \subseteq V_G$, any root vertex $v \in V_G$, and any integer $n \ge 1$, let
$$\mathcal{A}_n(v) = \bigl\{P \subseteq U : v \in P,\; |P| = n,\; P \text{ is connected in } G\bigr\}.$$
Then
$$|\mathcal{A}_n(v)| \le (e D)^{n - 1}.$$

**Proof.** Because $\deg_G(x) \le D$ for every $x \in V_G$, there exists a port labeling $\mathrm{port} : V_G \times \mathrm{Fin}\,D \to V_G$ such that every neighbor $y$ of $x$ in $G$ equals $\mathrm{port}(x, i)$ for at least one port $i \in \mathrm{Fin}\,D$ (`exists_port`). Given any $S \in \mathcal{A}_n(v)$, define a greedy discovery sequence $L_0 = [v]$ and $L_{k+1} = L_k \mathbin{\Vert} [w_k]$ for $0 \le k < n - 1$ (`Explore.pre`):

1. At step $k$, let $\mathrm{codes}(L_k) \subseteq \{0, \dots, |L_k| D - 1\}$ be the set of integer codes $c = j D + i$ ($0 \le j < |L_k|$, $0 \le i < D$) whose target vertex $u(c) = \mathrm{port}(L_k[j], i)$ lies in $S \setminus L_k$ and is adjacent to $L_k[j]$ in $G$.
2. Because $S$ is connected in $G$ and $|L_k| = k + 1 < n = |S|$, $\mathrm{codes}(L_k)$ is nonempty (`codes_nonempty`, `pre_spec`); define $c_k := \min \mathrm{codes}(L_k) < (k + 1) D \le (n - 1) D$ (`Explore.cs`, `cs_lt`) and append $w_k := u(c_k)$ to form $L_{k+1}$.

If $c_{k+1} < |L_k| D$, then $u(c_{k+1})$ was already a valid candidate in $\mathrm{codes}(L_k)$ distinct from $u(c_k)$, so $c_k = \min \mathrm{codes}(L_k) < c_{k+1}$; otherwise $c_k < |L_k| D \le c_{k+1}$. Thus $0 \le c_0 < c_1 < \dots < c_{n-2} < (n - 1) D$ is strictly increasing (`cs_lt_cs`, `cs_strictMono`). Sorting the $(n - 1)$-element subset $\mathrm{enc}(S) := \{c_0, \dots, c_{n-2}\} \subseteq \{0, \dots, (n - 1) D - 1\}$ reconstructs $(c_0, \dots, c_{n-2})$ and hence $L_{n-1}$ and $S = \mathrm{toFinset}(L_{n-1})$ uniquely (`dpre_eq_pre`, `eq_of_enc_eq`, `enc_mem`). Therefore $S \mapsto \mathrm{enc}(S)$ is an injection into $\binom{\{0, \dots, (n-1)D - 1\}}{n - 1}$, yielding
$$|\mathcal{A}_n(v)| \le \binom{(n - 1) D}{n - 1} \le \frac{((n - 1) D)^{n - 1}}{(n - 1)!} = \frac{(n - 1)^{n - 1}}{(n - 1)!} D^{n - 1} \le (e D)^{n - 1},$$
since $\frac{m^m}{m!} \le \sum_{j=0}^m \frac{m^j}{j!} \le e^m$ for every $m = n - 1 \ge 0$ (`animal_count_le`). $\blacksquare$

---

## 3. Theorem 1: Root-Step Decoupling in the Animal Generating Function ($m = 6 \to 3$)

Let $G$ be a locally finite simple graph on a finite type or decidable vertex type $\beta$ with $\deg_G(x) \le d$ ($d \ge 1$). Summing Lemma 2.1 over $n = |P| \ge 1$ for $0 \le x < (e d)^{-1}$ gives (`sum_connSets_pow_le`):
$$\sum_{\substack{P \subseteq U \text{ connected} \\ v \in P}} x^{|P|} \le \sum_{n=0}^{|U|-1} (e d)^n x^{n+1} \le \frac{x}{1 - e d x}.$$
Summing over root neighborhoods $\{N_\rho\}_{\rho \in I}$ with $|N_\rho| \le V$ gives (`sum_conn_meets_le`):
$$\sum_{P \in \mathcal{S}} x^{|P|} \le |I| \, \frac{V x}{1 - e d x}, \qquad \mathcal{S} := \Bigl\{P \subseteq U : P \text{ connected in } G,\; P \cap \bigcup_{\rho \in I} N_\rho \neq \varnothing\Bigr\}.$$

### Why Baseline `peierls_parts` Paid $V \cdot d$ Instead of $\max(V, d)$

In Tomar's `U1/MinCut/Peierls.lean`, `peierls_parts` sets $x = \frac{1}{8 e V d}$. With $V \ge 1$ and $d \ge 1$, this makes $e d x = \frac{1}{8 V} \le \frac{1}{8}$ (tiny!) and $\frac{V x}{1 - e d x} \le \frac{1}{14}$ (also tiny, only needing $\le \ln 2 \approx 0.6931$), at the catastrophic cost of multiplying $V \sim \tilde{m}^{-3}$ and $d \sim \tilde{m}^{-3}$ in $\varepsilon = q / x = 8 e V d q \sim \tilde{m}^{-6} q$.

Notice that the two requirements on $x > 0$ are **additive, not multiplicative**:
1. Geometric convergence of the animal series requires $e d x \le \frac{1}{2}$, i.e., $x \le \frac{1}{2 e d}$.
2. Boundedness of the per-root expected cluster weight requires $\frac{V x}{1 - e d x} \le \frac{1}{2} \le \ln 2$, which under $1 - e d x \ge \frac{1}{2}$ holds as soon as $V x \le \frac{1}{4}$, i.e., $x \le \frac{1}{4 V}$.

Choosing the single weight
$$x := \frac{1}{2 \max(2 V,\, e d)}$$
satisfies **both** conditions simultaneously without multiplying $V$ and $d$!

### Theorem 1 (`peierls_parts_max`)

Let $G$ be a locally finite simple graph with $\deg_G(x) \le d$ ($d \ge 1$). Let $\delta \in [0, 1]$, $q \ge 0$, $V \ge 1$, $S_{\mathrm{all}}$ be a finite Bernoulli index set, $U$ be a finite vertex set, and $M(D)$ be a random vertex set such that $\mathbb{E}_\delta[\mathbf{1}_{W \subseteq M(D)}] \le q^{|W|}$ for every $W \subseteq U$. For each $D \subseteq S_{\mathrm{all}}$, let $\mathcal{P}(D)$ be a pairwise disjoint family of subsets of $M(D) \cap U$ that are connected in $G$. Let $\{N_\rho\}_{\rho \in I}$ satisfy $|N_\rho| \le V$ for all $\rho \in I$, and assume
$$\varepsilon_{\max} := 2 \max(2 V,\, e d) \, q \le 1.$$
Then for every $u_0 > 0$,
$$\mathbb{P}_\delta\Biggl(\sum_{\substack{P \in \mathcal{P}(D) \\ P \cap \bigcup_{\rho \in I} N_\rho \neq \varnothing}} |P| \ge u_0\Biggr) \le 2^{|I|} \, \varepsilon_{\max}^{u_0}.$$
Moreover (`epsMax_lt_epsTomar`), for all $V \ge 1$, $d \ge 1$, and $q > 0$, $\varepsilon_{\max} \le \frac{1}{2} (8 e V d q) < 8 e V d q$.

**Proof.** If $q = 0$, any $D$ achieving $\sum |P| \ge u_0 > 0$ has a nonempty $P_0 \in \mathcal{P}(D)$, while $\mathbb{P}_\delta(P_0 \subseteq M(D)) \le 0^{|P_0|} = 0$, forcing the union-bound expectation over nonempty candidate families to vanish.

Now let $q > 0$ and set $x = \frac{1}{2 \max(2V, e d)} > 0$, so $q / x = \varepsilon_{\max} \in (0, 1]$. We verify:
1. $e d x = \frac{e d}{2 \max(2V, e d)} \le \frac{1}{2} < 1$, so $1 - e d x \ge \frac{1}{2}$.
2. $V x = \frac{2 V}{4 \max(2V, e d)} \le \frac{1}{4}$, hence $\frac{V x}{1 - e d x} \le \frac{1/4}{1/2} = \frac{1}{2}$.
3. Since $1 - \frac{1}{2} \le e^{-1/2}$, taking reciprocals yields $e^{1/2} \le 2$ (`exp_half_le_two`).

Let $\mathcal{F} \subseteq \mathcal{P}(\mathcal{S})$ denote the collection of all pairwise disjoint subfamilies $F \subseteq \mathcal{S}$ with $\sum_{P \in F} |P| \ge u_0$. For every $D \subseteq S_{\mathrm{all}}$, the filtered family $F(D) = \{P \in \mathcal{P}(D) : P \cap \bigcup_{\rho \in I} N_\rho \neq \varnothing\}$ satisfies $F(D) \subseteq \mathcal{S}$ (each $P \in \mathcal{P}(D)$ is nonempty because $P \cap \bigcup N_\rho \neq \varnothing$, connected in $G$, and contained in $U$), is pairwise disjoint, and satisfies $\bigsqcup_{P \in F(D)} P \subseteq M(D)$ with $|\bigsqcup_{P \in F(D)} P| = \sum_{P \in F(D)} |P|$. By the finite Bernoulli union bound over $F \in \mathcal{F}$ and $\varepsilon_{\max} \in (0, 1]$ (so $\varepsilon_{\max}^{\sum_{P \in F} |P|} \le \varepsilon_{\max}^{u_0}$),
$$\begin{aligned}
\mathbb{P}_\delta\Bigl(\sum_{P \in F(D)} |P| \ge u_0\Bigr)
&\le \sum_{F \in \mathcal{F}} \mathbb{P}_\delta\Bigl(\bigsqcup_{P \in F} P \subseteq M(D)\Bigr)
\le \sum_{F \in \mathcal{F}} q^{\sum_{P \in F} |P|} \\
&= \sum_{F \in \mathcal{F}} \varepsilon_{\max}^{\sum_{P \in F} |P|} x^{\sum_{P \in F} |P|}
\le \varepsilon_{\max}^{u_0} \sum_{F \subseteq \mathcal{S}} \prod_{P \in F} x^{|P|} \\
&= \varepsilon_{\max}^{u_0} \prod_{P \in \mathcal{S}} \bigl(1 + x^{|P|}\bigr)
\le \varepsilon_{\max}^{u_0} \exp\Bigl(\sum_{P \in \mathcal{S}} x^{|P|}\Bigr) \\
&\le \varepsilon_{\max}^{u_0} \exp\Bigl(|I| \, \frac{V x}{1 - e d x}\Bigr)
\le \varepsilon_{\max}^{u_0} \bigl(e^{1/2}\bigr)^{|I|}
\le 2^{|I|} \, \varepsilon_{\max}^{u_0}. \qquad \blacksquare
\end{aligned}$$

**Immediate Threshold Collapse ($m = 6 \to 3$):** Substituting Theorem 1 into Section 5 of [4] with $V = (2 R' + 4 L_c + 1)^3 = \tilde{O}(\tilde{m}^{-3})$, $d = (2 r' + 1)^3 = \tilde{O}(\tilde{m}^{-3})$, and $q = q_m = 3(\bar{r}_0 + 1)^3 \delta^{1/2} = 24 \delta^{1/2}$ (at $r_0 = 1$) replaces $\tilde{m}^{-6} \delta^{1/2}$ by $\tilde{m}^{-3} \delta^{1/2}$. The Section-5 regime condition becomes $\frac{1}{2K}(c_\delta^{\mathrm{sp}}(K) - \frac{1}{4 a_*}) > 3 \pi^2 v_{\mathrm{Cb}}(0) = 7.483065\ldots < 7.4831$, whose unique root lies in $[53.7562, 53.7565]$, lowering $K_*$ from $377.38$ to **$53.76$**!

---

## 4. Theorem 2: Direct Fine-Plaquette Witness Projection ($m = 3 \to 3/2$)

We next eliminate the second factor-of-$2$ loss in the exponent—namely, the Cauchy–Schwarz square root $q_m \propto \delta^{1/2}$ in `U1/MinCut/Coarse.lean` (`lemma_5_7`).

### Why Coarse Marking Paid $\delta^{1/2}$ and Why Direct Projection Pays $\delta^1$

Let $G_{\mathrm{box}} = (P_0, P_1, P_2)$ be any 3D coarse cubical partition (`CoarseBox3D`) of a fine box $\prod_{k=0}^2 [\mathrm{start}_k, \mathrm{stop}_k) \cap \mathbb{Z}^3$ into coarse intervals of positive integer lengths (`(P k).Pos`, i.e., every coarse cell side length is at least $1$). Each fine 3-cube with lower corner $c \in \mathbb{Z}^3$ inside the box belongs to a unique coarse cell $\mathrm{cellOf}(c) \in \mathbb{Z}^3$. Following `U1/Cubical/CoarseFine.lean` and `U1/MinCut/Coarse.lean`, a fine plaquette $p = (x, \mu) \in \mathbb{Z}^3 \times \mathrm{Fin}\,3$ (with normal direction $e_\mu$) lies on the boundary of at most **two** fine 3-cubes: $c_- = x - e_\mu$ and $c_+ = x$. Accordingly, for any coarse site $u \in \mathbb{Z}^3$,
$$\mathrm{faces}(u) := \bigl\{p \in S_{\mathrm{all}} : (c_-(p) \in \mathrm{Cubes} \land \mathrm{cellOf}(c_-(p)) = u) \lor (c_+(p) \in \mathrm{Cubes} \land \mathrm{cellOf}(c_+(p)) = u)\bigr\}.$$

Two exact geometric invariants hold unconditionally for every `CoarseBox3D`:

1. **Lemma 4.1 (Fiber Multiplicity $\mu_{\max} \le 2$ — `card_sites_of_common_plaq_le_two`):** For every fine plaquette $p$,
   $$\bigl|\{u \in \mathbb{Z}^3 : p \in \mathrm{faces}(u)\}\bigr| \le 2.$$
   *Proof:* Any $u$ with $p \in \mathrm{faces}(u)$ belongs to the 2-element set $\{\mathrm{cellOf}(x - e_\mu),\, \mathrm{cellOf}(x)\}$. $\blacksquare$

2. **Lemma 4.2 (Overlap Coarse Distance $r_{\mathrm{ov}} = 1$ — `distInf_le_one_of_common_plaq`):** If $p \in \mathrm{faces}(u_1) \cap \mathrm{faces}(u_2)$, then
   $$\|u_1 - u_2\|_\infty \le 1.$$
   *Proof:* If $u_1 = u_2$, $\|u_1 - u_2\|_\infty = 0$. Otherwise $\{u_1, u_2\} = \{\mathrm{cellOf}(c_-), \mathrm{cellOf}(c_+)\}$ with $c_- = x - e_\mu \in \mathrm{Cubes}$ and $c_+ = x \in \mathrm{Cubes}$. For coordinates $k \neq \mu$, $(c_-)_k = (c_+)_k$, so the $k$-th coarse indices agree. For $k = \mu$, $(c_+)_\mu = (c_-)_\mu + 1$, and because every interval in the partition $P_\mu$ has length $\ge 1$, two consecutive integers in $[\mathrm{start}_\mu, \mathrm{stop}_\mu)$ lie either in the same coarse interval or in adjacent coarse intervals (`natAbs_idx_add_one_sub_le_one`), giving $|(u_1)_\mu - (u_2)_\mu| \le 1$. $\blacksquare$

In Tomar's `lemma_5_7` (`U1/MinCut/Coarse.lean`), given an arbitrary set $W$ of coarse sites (which **can** contain adjacent coarse sites $u_1, u_2$ with $\|u_1 - u_2\|_\infty = 1$ sharing an interface plaquette $p \in D$), a single defect plaquette $p \in D$ can mark **two** coarse sites in $W$. Consequently, for a general $W$, $\mathbb{P}_\delta(W \subseteq \mathrm{marks}(D)) \le (F_{\max} \delta)^{|W|/2} \le (F_{\max} \delta^{1/2})^{|W|}$, where the exponent $|W|/2$ is tight for a single shared plaquette marking a pair $\{u_1, u_2\}$.

**Crucial Structural Observation:** In Section 5 (`Proposition 5.9` and `Lemma 5.25`), the sum $\sum_{P \in \mathcal{P}_{\mathrm{hit}}(D)} |P| \ge u_0$ is taken over **`r'`-connected components** $P \in \mathrm{parts}(\mathrm{marks}(D), r')$ with coarse linkage radius $r' = 2 R_* + 2 \ge 2 \ge 1$!
- **Across distinct $r'$-components $P_1 \neq P_2$:** Because $r' \ge 1 = r_{\mathrm{ov}}$, no fine plaquette $p$ can touch both $P_1$ and $P_2$! If $p \in \mathrm{faces}(u_1) \cap \mathrm{faces}(u_2)$ with $u_1 \in P_1$ and $u_2 \in P_2$, Lemma 4.2 gives $\|u_1 - u_2\|_\infty \le 1 \le r'$, so $u_1$ and $u_2$ belong to the **same** $r'$-component ($P_1 = P_2$).
- **Within each $r'$-component $P$:** Choose for each marked coarse site $u \in \mathrm{marks}(D)$ a witness defect plaquette $\pi_D(u) \in \mathrm{faces}(u) \cap D$, and define the projected fine-plaquette set
  $$F_P := \{\pi_D(u) : u \in P\} \subseteq D.$$
  By Lemma 4.1, each plaquette in $F_P$ is the witness of at most $2$ coarse sites in $P$, so
  $$|P| \le 2 |F_P|, \qquad \text{i.e.,} \qquad |F_P| \ge \frac{|P|}{2}.$$
  By Lemma 4.2 and $r' \ge 1$, the sets $\{F_P\}_{P \in \mathrm{parts}(\mathrm{marks}(D), r')}$ are **strictly pairwise disjoint** subsets of $D$ (`projPart_disjoint_of_ne`)!
- **Plaquette-graph connectedness and $O(\tilde{m}^{-3})$ degree:** Define the induced $r'$-step graph `plaqGraph` on fine plaquettes in $S_{\mathrm{all}}$ by declaring $p_1 \neq p_2$ adjacent iff there exist $u_1, u_2 \in U_{\mathrm{sites}}$ with $p_1 \in \mathrm{faces}(u_1)$, $p_2 \in \mathrm{faces}(u_2)$, and $\|u_1 - u_2\|_\infty \le r'$.
  1. Every $r'$-walk in $P$ maps under $\pi_D$ (skipping consecutive equal steps $\pi_D(b) = \pi_D(c)$) to a walk in `plaqGraph` inside $F_P$, so $F_P$ is connected in `plaqGraph` (`projPart_isConnSet`).
  2. For any fine plaquette $p_1$, there are at most $2$ coarse sites $u_1 \in U_{\mathrm{sites}}$ with $p_1 \in \mathrm{faces}(u_1)$ (Lemma 4.1), for each such $u_1$ at most $(2 r' + 1)^3$ coarse sites $u_2$ with $\|u_1 - u_2\|_\infty \le r'$, and for each $u_2$ at most $F_{\max} := \max_{u \in U_{\mathrm{sites}}} |\mathrm{faces}(u)|$ fine plaquettes $p_2 \in \mathrm{faces}(u_2)$. Hence (`plaqGraph_degree_le`)
     $$\deg_{\mathrm{plaqGraph}}(p_1) \le d_{\mathrm{pl}} := 2 F_{\max} (2 r' + 1)^3.$$
     Note that in Tomar's canonical specialization (`R2.canon`, $r_0 = 1$, $\bar{r}_0 = 2 r_0 - 1 = 1$), $F_{\max} = 3(\bar{r}_0 + 1)^3 = 24$ is an $O(1)$ constant independent of $\tilde{m}$, so $d_{\mathrm{pl}} = 48 (2 r' + 1)^3 = \tilde{O}(\tilde{m}^{-3})$ (avoiding any double counting of coarse volume!).
  3. Lift each root neighborhood $N_\rho \subseteq \mathbb{Z}^3$ ($|N_\rho| \le V$) to $N_\rho^{\mathrm{pl}} := \bigcup_{u \in N_\rho \cap U_{\mathrm{sites}}} \mathrm{faces}(u)$, which satisfies $|N_\rho^{\mathrm{pl}}| \le V_{\mathrm{pl}} := F_{\max} V$. Whenever $u \in P \cap N_\rho$, its witness $\pi_D(u)$ lies in $F_P \cap N_\rho^{\mathrm{pl}}$.

### Theorem 2 (`peierls_parts_plaquette`)

Let $G_{\mathrm{box}}$ be any `CoarseBox3D`, let $S_{\mathrm{all}}$ be a finite set of fine plaquettes, and let $U_{\mathrm{sites}}$ be a finite set of coarse sites such that $|\mathrm{faces}(u)| \le F_{\max}$ for all $u \in U_{\mathrm{sites}}$, with $F_{\max} \ge 1$ and coarse linkage radius $r' \ge 1$. Let $\delta \in [0, 1]$, $V \ge 1$, and $\{N_\rho\}_{\rho \in I}$ satisfy $|N_\rho| \le V$. Define
$$\varepsilon_{\mathrm{sharp}} := \sqrt{4 F_{\max} \max\bigl(V,\, e (2 r' + 1)^3\bigr)} \cdot \delta^{1/2},$$
and assume $\varepsilon_{\mathrm{sharp}} \le 1$. Then for every $u_0 > 0$,
$$\mathbb{P}_\delta\Biggl(\sum_{\substack{P \in \mathrm{parts}(\mathrm{marks}(D), r') \\ P \cap \bigcup_{\rho \in I} N_\rho \neq \varnothing}} |P| \ge u_0\Biggr) \le 2^{|I|} \, \varepsilon_{\mathrm{sharp}}^{u_0}.$$

**Proof.** If $\delta = 0$, the Bernoulli measure concentrates entirely on $D = \varnothing$, for which $\mathrm{marks}(\varnothing) = \varnothing$ and the sum is $0 < u_0$, so the left-hand side is $0 \le 2^{|I|} \varepsilon_{\mathrm{sharp}}^{u_0}$.

Now assume $\delta > 0$. By injectivity of $P \mapsto F_P$ on $\mathrm{parts}(\mathrm{marks}(D), r')$ (`projPart_injOn`, which follows from pairwise disjointness $F_{P_1} \cap F_{P_2} = \varnothing$ and nonemptiness of $F_P$) and $|P| \le 2 |F_P|$ (`card_part_le_two_mul_projPart`), every configuration $D \subseteq S_{\mathrm{all}}$ satisfying $\sum_{P \in \mathcal{P}_{\mathrm{hit}}(D)} |P| \ge u_0$ satisfies
$$\sum_{\substack{F \in \mathcal{P}_{\mathrm{pl}}(D) \\ F \cap \bigcup_{\rho \in I} N_\rho^{\mathrm{pl}} \neq \varnothing}} |F| \;\ge\; \frac{1}{2} \sum_{P \in \mathcal{P}_{\mathrm{hit}}(D)} |P| \;\ge\; \frac{u_0}{2},$$
where $\mathcal{P}_{\mathrm{pl}}(D) = \{F_P : P \in \mathrm{parts}(\mathrm{marks}(D), r')\}$. Every $F_P \in \mathcal{P}_{\mathrm{pl}}(D)$ is a subset of $D \cap S_{\mathrm{all}}$ and is connected in `plaqGraph`, the family $\mathcal{P}_{\mathrm{pl}}(D)$ is pairwise disjoint, and the exact fine-plaquette Bernoulli cylinder bound `berAvg_subset_le` holds with **$q = \delta$** ($\mathbb{P}_\delta(W \subseteq D) \le \delta^{|W|}$). Applying Theorem 1 (`peierls_parts_max`) on `plaqGraph` with $V_{\mathrm{pl}} = F_{\max} V$, $d_{\mathrm{pl}} = 2 F_{\max} (2 r' + 1)^3$, $q = \delta$, and threshold $u_0 / 2 > 0$ gives the rate
$$\varepsilon_{\mathrm{pl}} = 2 \max\bigl(2 V_{\mathrm{pl}},\, e d_{\mathrm{pl}}\bigr) \delta = 4 F_{\max} \max\bigl(V,\, e (2 r' + 1)^3\bigr) \delta = \varepsilon_{\mathrm{sharp}}^2 \le 1,$$
and therefore
$$\mathbb{P}_\delta\Bigl(\sum_{P \in \mathcal{P}_{\mathrm{hit}}(D)} |P| \ge u_0\Bigr) \le 2^{|I|} \, \varepsilon_{\mathrm{pl}}^{u_0 / 2} = 2^{|I|} \bigl(\varepsilon_{\mathrm{sharp}}^2\bigr)^{u_0 / 2} = 2^{|I|} \, \varepsilon_{\mathrm{sharp}}^{u_0}. \qquad \blacksquare$$

**Drop-In Compatibility with Section 5 of [4]:** Notice that Theorem 2 bounds the **exact same coarse random variable** $\sum_{P \in \mathrm{parts}(\mathrm{marks}(D), r'),\, P \cap \bigcup_{\rho \in I} N_\rho \neq \varnothing} |P| \ge u_0$ with the **exact same prefactor** $2^{|I|}$ as Tomar's `peierls_parts` (`Proposition 5.9` and `Lemma 5.25` in [4])! Not a single downstream contour, cohomology, or Göpfert–Mack normal-form lemma in Sections 3–8 of [4] changes; $\varepsilon_{\mathrm{Tomar}}$ in equation (5.8) of [4] is simply replaced by $\varepsilon_{\mathrm{sharp}}$.

---

## 5. Theorems 3 & 4: Certified Saddle-Point Thresholds and Asymptotic Regime ($K_* = 14.60$)

### 5.1. Certified 3D Lattice Coulomb Potential and Debye Thresholds

Let $v_{\mathrm{Cb}}(0) = (2\pi)^{-3} \int_{[-\pi, \pi]^3} (6 - 2\sum_{\mu=1}^3 \cos k_\mu)^{-1}\,dk$ be the 3D lattice Coulomb Green's function at the origin (the Watson integral [9, 10]). Using the heat-kernel splitting at $T = 16/3$,
$$v_{\mathrm{Cb}}(0) = \frac{1}{2} \int_0^{16/3} e^{-3 s} I_0(s)^3\,ds + \frac{1}{2} \int_{16/3}^\infty e^{-3 s} I_0(s)^3\,ds,$$
exact rational series integration on $[0, 16/3]$ and asymptotic Bessel enclosure on $[16/3, \infty)$ (`verify_ymb18.py`, Suite 1, cross-checking `U1/Numerics/Watson/Rat.lean` in [6]) certify:
$$v_{\mathrm{Cb}}(0) \in [0.2527310098586,\, 0.2527310098631], \qquad \pi^2 v_{\mathrm{Cb}}(0) \in [2.4943550871,\, 2.4943550876].$$
Consequently (`debye_thresholds_certified`),
$$6 \pi^2 v_{\mathrm{Cb}}(0) < 14.9662, \qquad 3 \pi^2 v_{\mathrm{Cb}}(0) < 7.4831, \qquad \frac{3}{2} \pi^2 v_{\mathrm{Cb}}(0) < 3.7416,$$
and in fact even with Tomar's rounded weak-coupling exponent $2.49436$, one has $\frac{3}{2} \times 2.49436 = 3.74154 < 3.7416$.

### 5.2. Exact Saddle-Point Bijection and Certified Root Enclosures (`Theorem 3`)

By Lemma 2.6 of [4], for every $K > e/2$, the removed-plaquette defect weight $\delta(K, \beta)$ at $\tau = K \beta$ satisfies $\delta(K, \beta) \le \exp(-(2 K \beta)(\frac{c_\delta^{\mathrm{sp}}(K) - 1/(4 a_*(K))}{2 K} - o_{\beta \to \infty}(1)))$, where $a_*(K) > e/2$ is the unique root of $a_* = K \ln(2 a_*)$ and $c_\delta^{\mathrm{sp}}(K) = a_*(\frac{1}{2} \ln(2 a_*) - 1) + 1$. Parametrizing by $t = \ln(2 a_*) > 1$ yields (`Kof`, `Fsp`, `Gsp` in Part V of `YMB18.lean`):
$$K(t) = \frac{e^t}{2 t}, \qquad F_{\mathrm{sp}}(t) := \frac{c_\delta^{\mathrm{sp}}(K(t))}{2 K(t)} = \frac{t(t - 2)}{4} + t e^{-t}, \qquad G_{\mathrm{sp}}(t) := \frac{c_\delta^{\mathrm{sp}}(K(t)) - \frac{1}{4 a_*}}{2 K(t)} = F_{\mathrm{sp}}(t) - \frac{t}{2 e^{2 t}}.$$
Differentiating on $(1, \infty)$ gives (`hasDerivAt_Kof`, `hasDerivAt_Fsp`, `hasDerivAt_Gsp`):
$$K'(t) = \frac{e^t (t - 1)}{2 t^2} > 0, \qquad F_{\mathrm{sp}}'(t) = (t - 1)\Bigl(\frac{1}{2} - e^{-t}\Bigr) > 0, \qquad G_{\mathrm{sp}}'(t) = F_{\mathrm{sp}}'(t) + \frac{2 t - 1}{2 e^{2 t}} > 0,$$
since $e^{-t} < e^{-1} < 1/2$ for all $t > 1$. Thus $K : (1, \infty) \to (e/2, \infty)$ is a strictly increasing $C^\infty$ bijection with inverse $t_*(K)$ (`Kof_strictMonoOn`, `exists_Kof_eq`, `tStar_strictMonoOn`), and $K \mapsto G_{\mathrm{sp}}(t_*(K))$ is strictly increasing on $(e/2, \infty)$ (`Gsp_strictMonoOn`, `cspCorr_div_strictMonoOn`).

Using degree-18 rational Taylor bounds (`exp_le_of_taylor`, `le_exp_of_taylor` in `YMB18.lean`, independently verified at degree 26 in `verify_ymb18.py`), we certify all three Peierls crossover thresholds:

| Peierls Regime | Multiplier $m$ | Threshold $c_m$ | Unique Root $K_*^{\mathrm{root}}$ Enclosure | Certified $K_*$ | Certified $G_{\mathrm{sp}}(t_*(K_*))$ | Margin $G_{\mathrm{sp}}(t_*(K_*)) - c_m$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| Baseline [4] | $6$ | $14.9662$ | $[377.36345,\, 377.36360]$ | $377.38$ | $\ge 14.9663$ | $\ge 1.0 \times 10^{-4}$ |
| Theorem 1 (`peierls_parts_max`) | $3$ | $7.4831$ | $[53.7562,\, 53.7565]$ | $53.76$ | $\ge 7.4833$ | $\ge 2.0 \times 10^{-4}$ |
| **Theorem 2 (`peierls_parts_plaquette`)** | **$3/2$** | **$3.7416$** | **$[14.5902,\, 14.5905]$** | **$14.60$** | **$\ge 3.7432$** | **$\ge 1.6 \times 10^{-3}$** |

The threshold reduction ratio is exact (`Kstar_reduction_ratio`):
$$\frac{K_*^{\mathrm{old}}}{K_*^{\mathrm{new}}} = \frac{377.38}{14.60} = \frac{18869}{730} = 25.847945\ldots > 25.8479.$$

### 5.3. Theorem 4: Sharpened Section-5 Asymptotic Regime for Every $K > 14.60$

Let $s_1(\tau) = 2 R'(\tau) + 4 L_c(\tau) + 1$ and $s_2(\tau) = 2 r'(\tau) + 1$. By `sizes_le` in `U1/MinCut/Regime.lean`, $0 < s_1(\tau) \le b_1 \frac{\ln(1/\tilde{m}(\tau)) + 1}{\tilde{m}(\tau)}$ and $0 \le s_2(\tau) \le b_2 \frac{\ln(1/\tilde{m}(\tau)) + 1}{\tilde{m}(\tau)}$ whenever $0 < \tilde{m}(\tau) \le 1$. Taking logarithms of $\varepsilon_{\mathrm{sharp}} = \sqrt{4 F_{\max} \max(s_1^3, e s_2^3)} \cdot \sqrt{\delta}$ yields (`log_epsSharpScale_le`):
$$\ln \varepsilon_{\mathrm{sharp}} \le \frac{1}{2} \ln\Bigl(4 F_{\max} \max\bigl(b_1^3,\, e b_2^3\bigr)\Bigr) + \frac{3}{2} \ln\frac{1}{\tilde{m}(\tau)} + \frac{3}{2} \ln\Bigl(\ln\frac{1}{\tilde{m}(\tau)} + 1\Bigr) + \frac{1}{2} \ln \delta.$$

For **every** $K > 14.60$:
1. By `Gsp_ge_at_14_60`, $G_{\mathrm{sp}}(t_*(K)) \ge 3.7432 > 3.7416$, so $\varepsilon_K := \frac{1}{2}(G_{\mathrm{sp}}(t_*(K)) - 3.7416) \ge 8 \times 10^{-4} > 0$.
2. Eventually as $\beta \to \infty$ (with $\tau = K \beta$), $\ln(1/\tilde{m}(\tau)) \le \ln 2 + 2.49436 \tau$ and $\delta(K, \beta) \le \exp(-(2 \tau)(G_{\mathrm{sp}}(t_*(K)) - \varepsilon_K)) = \exp(-(2 \tau)(3.7416 + \varepsilon_K))$.
3. Because $\frac{3}{2} \times 2.49436 = 3.74154 < 3.7416$, the linear coefficients in $\tau = K \beta$ combine to
   $$\Bigl(\frac{3}{2} \times 2.49436 - (3.7416 + \varepsilon_K)\Bigr) \tau = (-0.00006 - \varepsilon_K) \tau \le -\varepsilon_K \tau,$$
   while $\frac{3}{2} \ln(\ln(1/\tilde{m}(\tau)) + 1) \le \frac{3}{2} \ln 5 + \frac{3}{2} \ln \tau \le \frac{\varepsilon_K}{2} \tau + \frac{3}{2} \ln 5$ eventually since $\ln \tau = o(\tau)$.
4. Hence for every $M \in \mathbb{R}$, eventually in $\beta$ (whenever $\delta(K, \beta) > 0$), $\ln \varepsilon_{\mathrm{sharp}} \le -M$ (`eventually_log_epsSharp_le`), and for every $\eta > 0$, eventually both $\varepsilon_{\mathrm{sharp}} \le \frac{1}{2}$ and $\eta_T^{\mathrm{sharp}} = \frac{C_{\mathrm{num}}}{|\ln \varepsilon_{\mathrm{sharp}}|} \le \eta$ hold simultaneously (`eventually_regime_sharp`). In particular, instantiating `eventually_log_epsSharp_le` at $M = \max\bigl(\ln 2,\, C_{\mathrm{num}}/\eta,\, 3 C_{\mathfrak{B}} \ln(2^{30}\cdot 26 e)\bigr)$ simultaneously satisfies all three conditions of equation `(5.10)` in [4] ($\varepsilon_{\mathrm{sharp}} \le 1/2$, $2^{29}\cdot 26 e\,\varepsilon_{\mathrm{sharp}}^{1/(3 C_{\mathfrak{B}})} \le 1/2$, and $\eta_T^{\mathrm{sharp}} \le \eta$) for every $K > 14.60$. $\blacksquare$

---

## 6. Theorem 5: All-Coupling String-Tension Gain and Collapse of the Intermediate Binding Scale

Replacing Lemma 5.12 (`peierls_parts` + `eventually_log_epsB_le`) in [4, 6] by Theorem 2 (`peierls_parts_plaquette`) + Theorem 4 (`eventually_log_epsSharp_le`) lowers $K_*$ from $377.38$ to **$14.60$** in Theorem 1.2 of [4] without altering any constant in the Göpfert–Mack normal-form expansion (`c_g = 1/4`, `c_L = 1.6 \times 10^{-19}`, prefactor $1.35 \times 10^{-4}$). We establish three quantitative consequences in Part VI of `YMB18.lean`:

1. **All-Coupling Area Law from $K_* = 14.60$ (`areaLaw_of_explicit_14_60`, `areaLawExplicitAt_mono`):** `AreaLawExplicitAt 14.60` strictly implies `AreaLawExplicitAt 53.76`, `AreaLawExplicitAt 377.38`, and—instantiating at $K = 15 > 14.60$ and $\tilde{\beta} = \max(\beta, \beta_0(15))$—the unconditional all-coupling area law `AreaLawProp` for every $\beta > 0$.
2. **Exponential Weak-Coupling String-Tension Gain (`sigma_explicit_gain_ratio`):** Define
   $$\sigma_{\mathrm{explicit}}(K, \beta) := 1.35 \times 10^{-4} \cdot \frac{1}{4} \cdot 1.6 \times 10^{-19} \, (K \beta)^{-1/2} \exp\bigl(-2.49436 \, K \beta\bigr).$$
   For every $\beta > 0$, comparing the supremum/threshold limit $K \downarrow 14.60$ against Tomar's baseline $K \downarrow 377.38$ gives the exact ratio
   $$\frac{\sigma_{\mathrm{explicit}}(14.60, \beta)}{\sigma_{\mathrm{explicit}}(377.38, \beta)} = \sqrt{\frac{377.38}{14.60}} \, \exp\bigl(2.49436 \times (377.38 - 14.60) \, \beta\bigr) = \sqrt{\frac{18869}{730}} \, \exp\Bigl(\frac{1131129901}{1250000} \beta\Bigr) > 5 \exp\bigl(904.9039 \, \beta\bigr),$$
   because $\frac{18869}{730} = 25.8479\ldots > 25 = 5^2$ and $\frac{1131129901}{1250000} = 904.9039208 > 904.9039$. Even at $\beta = 1$, this sharpens the explicit exponential factor by more than $5 e^{904.9039} > 10^{393}$, and as $\beta \to \infty$ it improves the asymptotic exponential decay rate $\lim_{\beta \to \infty} \bigl(-\frac{1}{\beta} \ln \sigma(\beta)\bigr)$ from $941.3216$ down to **$36.4177$** (a $25.85\times$ reduction in the exponential mass-gap decay exponent!).
3. **Collapse of the Intermediate-Coupling Binding Scale (`binding_margin_collapse`):** As analyzed in Supplement §S1.4 of [4] (`U1/Numerics/Constants.lean:245-267` in [6]) and Physics Commons Issue `#7343`, the onset scale $\tau_{\mathrm{bind}} = K \beta_{\mathrm{bind}}$ of the Section-5 contour regime is inversely proportional to the Peierls excess rate $\gamma_T(K) := G_{\mathrm{sp}}(t_*(K)) - c_m$: specifically, at $(c_g, c_s, r_0) = (1/4, 1, 1)$ one has $C_1 = 22{,}140{,}007$, $C_{\mathrm{seal}} = 726$, $C_\star' = C_1 + 2 C_{\mathrm{seal}} = 22{,}141{,}459$, $C_{\mathrm{resp}}(1) = 8{,}306{,}860{,}875$, and $C_{\mathfrak{B}}(1) = 30 C_\star' + 170 C_{\mathrm{resp}}(1) + 30 = 1{,}412{,}830{,}592{,}550 \approx 1.413 \times 10^{12}$, so condition `(5.10)` requires $|\ln \varepsilon| \ge 3 C_{\mathfrak{B}}(1) \ln(2^{30} \cdot 26 e) \approx 1.062 \times 10^{14}$, giving $\tau_{\mathrm{bind}}(K) \asymp \frac{3 C_{\mathfrak{B}}(1) \ln(2^{30} \cdot 26 e)}{\gamma_T(K)}$ and $\beta_{\mathrm{bind}}(K) = \frac{\tau_{\mathrm{bind}}(K)}{K} \asymp \frac{3 C_{\mathfrak{B}}(1) \ln(2^{30} \cdot 26 e)}{K \gamma_T(K)}$.
   - In Tomar's baseline ($m = 6$, $c_6 = 14.9662$) at $K = 378$ (the canonical integer choice in `Statement.lean`), degree-18 Taylor enclosures certify $t_*(378) \in [8.803150, 8.803152]$ and $G_{\mathrm{sp}}(t_*(378)) \in [14.973610, 14.973618]$, so $\gamma_T^{\mathrm{old}}(378) \le 0.007418$.
   - Under Theorem 2 ($m = 3/2$, $c_{3/2} = 3.7416$), choosing $K = 30 > 14.60$ gives $t_*(30) \ge 5.863007$, $G_{\mathrm{sp}}(t_*(30)) \ge 5.678852$, and $\gamma_T^{\mathrm{new}}(30) \ge 1.937252 > 261 \times 0.007418 \ge 261 \, \gamma_T^{\mathrm{old}}(378)$, certifying a **$> 261\times$ reduction** in the binding Villain scale $\tau_{\mathrm{bind}}$ and a **$> 20.7\times$ reduction** in $\beta_{\mathrm{bind}}$ ($30 \gamma_T^{\mathrm{new}}(30) > 20.7 \times 378 \gamma_T^{\mathrm{old}}(378)$).
   - At fixed $K = 378$, $\gamma_T^{\mathrm{new}}(378) \ge 11.232010 > 1514 \times 0.007418 \ge 1514 \, \gamma_T^{\mathrm{old}}(378)$, certifying a **$> 1514\times$ reduction** in both $\tau_{\mathrm{bind}}$ and $\beta_{\mathrm{bind}}$.
   - Complementarily, in the strong-coupling tree-polymer regime ($\beta \le \beta_{\mathrm{sc}} = 0.0424$ from `#7343`, with animal base $\alpha_9 = 9^9 / 8^8 = 387420489 / 16777216$), `verify_ymb18.py` (Suite 4) certifies in exact rational arithmetic that $\alpha_9 (e^{0.0424}/I_0(0.0424) - 1) < \frac{99}{100} < 1$.

---

## 7. Exact 1-to-1 Theorem Correspondence Table

Every theorem in this proof corresponds directly to a machine-checked declaration in `YMB18.lean` (Lean `v4.35.0` + Mathlib `v4.35.0`, `-DwarningAsError=true`, `0 sorry`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) and to an exact `fractions.Fraction` check in `verify_ymb18.py`:

| Mathematical Result | Lean 4.35.0 Declaration (`YMB18.lean`) | Exact Rational Verifier (`verify_ymb18.py`) |
| :--- | :--- | :--- |
| Product Bernoulli cylinder bound $\mathbb{P}_\delta(W \subseteq D) \le \delta^{\|W\|}$ | `YMB18.berAvg_subset_indicator`, `YMB18.berAvg_subset_le` | `audit_coarse_grid_and_peierls` ($2^8 = 256$ exact states) |
| Lemma 2.1: Port-code animal bound $\|\mathcal{A}_n(v)\| \le (e D)^{n-1}$ | `YMB18.animal_count_le` | Suite 4 ($\alpha_9 = 9^9 / 8^8$ strong-coupling check) |
| **Theorem 1**: Root-step decoupled Peierls bound ($m = 6 \to 3$) | `YMB18.peierls_parts_max`, `YMB18.epsMax_lt_epsTomar` | Suite 3 ($m = 3$ root & margin) + Control 1 |
| Lemma 4.1: 3D coarse-to-fine fiber multiplicity $\mu_{\max} \le 2$ | `YMB18.CoarseBox3D.card_sites_of_common_plaq_le_two` | `audit_coarse_grid_and_peierls` + Control 3 |
| Lemma 4.2: 3D coarse-to-fine overlap distance $r_{\mathrm{ov}} = 1$ | `YMB18.CoarseBox3D.distInf_le_one_of_common_plaq` | `audit_coarse_grid_and_peierls` + Control 2 |
| Witness projection $\|P\| \le 2 \|F_P\|$, $F_{P_1} \cap F_{P_2} = \varnothing$, connectedness, degree $\le 2 F_{\max}(2r'+1)^3$ | `YMB18.card_part_le_two_mul_projPart`, `YMB18.projPart_disjoint_of_ne`, `YMB18.projPart_isConnSet`, `YMB18.plaqGraph_degree_le` | `audit_coarse_grid_and_peierls` + Controls 2 & 3 |
| **Theorem 2**: Direct fine-plaquette Peierls bound ($m = 3 \to 3/2$) | `YMB18.peierls_parts_plaquette` | `audit_coarse_grid_and_peierls` + Controls 2 & 3 |
| 3D Watson integral $v_{\mathrm{Cb}}(0)$ & Debye thresholds ($m = 6, 3, 3/2$) | `YMB18.debye_thresholds_certified` | `certify_watson_debye` (Suite 1) + Control 7 |
| **Theorem 3**: Saddle bijection & certified roots/margins ($K_* = 377.38, 53.76, 14.60$) | `YMB18.Kof_strictMonoOn`, `YMB18.Gsp_strictMonoOn`, `YMB18.root_m6_mem`, `YMB18.root_m3_mem`, `YMB18.root_m3_2_mem`, `YMB18.Gsp_ge_at_14_60` | `saddle_bounds_at_t` (Suite 3) + Controls 4–6 |
| **Theorem 4**: Asymptotic regime $\ln \varepsilon_{\mathrm{sharp}} \to -\infty$, $\eta_T^{\mathrm{sharp}} \to 0$ for all $K > 14.60$ | `YMB18.log_epsSharpScale_le`, `YMB18.eventually_log_epsSharp_le`, `YMB18.eventually_regime_sharp` | Suite 3 ($G_{\mathrm{sp}}(t_*(14.60)) \ge 3.7432 > 3.7416$) |
| **Theorem 5**: All-coupling area law, $> 5 e^{904.9039\beta}$ gain, $> 261\times$ $\tau_{\mathrm{bind}}$ collapse | `YMB18.areaLaw_of_explicit_14_60`, `YMB18.sigma_explicit_gain_ratio`, `YMB18.binding_margin_collapse` | Suite 4 (weak, intermediate, strong regimes) |

---

## References

1. A. M. Polyakov, *Compact gauge fields and the infrared catastrophe*, Phys. Lett. B **59** (1975), 82–84.
2. A. M. Polyakov, *Quark confinement and topology of gauge theories*, Nucl. Phys. B **120** (1977), 429–458.
3. M. Göpfert and G. Mack, *Proof of confinement of static quarks in 3-dimensional $U(1)$ lattice gauge theory for all values of the coupling constant*, Commun. Math. Phys. **82** (1982), 545–606.
4. T. S. Tomar, *Area law for three-dimensional $U(1)$ lattice gauge theory with the Wilson action at every coupling*, arXiv:2611.38488v1 (2026); companion Zenodo records `23749879` and `24628711`.
5. OpenRSI Physics Commons Issue `#4338` (accepted node contribution for `YM-B18`) and Issue `#7343` (identifying the Section-5 $m = 6$ Peierls multiplier and intermediate-coupling floor open problem on `YM-B18`).
6. T. S. Tomar, `u1-wilson-area-law-lean` (Lean 4 formalization of [4], commit `9f8ec8a3779a3bfec56965bc9a633651cddae320`, 2026).
7. J. Ginibre, *General formulation of Griffiths' inequalities*, Commun. Math. Phys. **16** (1970), 310–328.
8. J. Fröhlich and Y. M. Park, *Correlation inequalities and the thermodynamic limit for classical and quantum continuous systems*, Commun. Math. Phys. **59** (1978), 235–266.
9. G. N. Watson, *Three triple integrals*, Quart. J. Math. Oxford **10** (1939), 266–276.
10. M. L. Glasser and I. J. Zucker, *Extended Watson integrals for the cubic lattices*, Proc. Natl. Acad. Sci. USA **74** (1977), 1800–1801.
11. D. A. Klarner, *Cell growth problems*, Canad. J. Math. **19** (1967), 851–863.
12. R. Kotecký and D. Preiss, *Cluster expansion for abstract polymer models*, Commun. Math. Phys. **103** (1986), 491–498.
