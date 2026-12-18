# What to read

This folder proves in Lean 4 selected results of the paper *Bose–Einstein Condensation Proved in the 3D Bose–Hubbard Model at Low Filling and Temperature for Every On-Site Repulsion*: Remark 2.1 (the planar route bound), the identification of hard-core bosons with the spin-½ XY model in Corollary C and the deduction of Corollary C from Theorem A, three steps of the proof of Theorem A, the passage to the hard core and to zero temperature in Theorem A′, and the trial-state bound in the proof of Corollary 8.1.

Theorem A, Theorem A′ and Corollary 8.1 are not proved here. Their proofs rest on the Feynman–Kac path-measure estimates of Sections 4 and 5 for continuous-time lattice random walks and on results of the cited preprint on dilute Bose gases; Lean's library has no continuous-time random walks or Feynman–Kac formula, and these estimates are not formalized. Both Theorem A and Theorem A′ are stated in Lean. Each deduction uses an explicit hypothesis, either Theorem A, its finite-repulsion positive-temperature case, or the corresponding case of Theorem A′. No cited result is assumed by any theorem. Lean reports for every theorem only its three standard axioms `propext`, `Classical.choice` and `Quot.sound`, and there are no custom axioms; the hypotheses of each theorem are listed in its statement. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps the claims of the paper to their theorems, or says that a claim is not proved.

## The definitions

`BoseHubbard/Defs/Routes.lean` (Remark 2.1):

- A route is a finite list of vertices. `supDist` is the sup-distance on `ℤ × ℤ`; `torusSupDist` is the sup-distance on the square discrete torus `(ℤ/mℤ)²`, built from the cyclic distance `min(z, m − z)` in each coordinate. `IsRouteFor d a b γ` says that `γ` starts at `a`, ends at `b`, and each step has `d`-distance at most one; nearest-neighbour routes and routes with diagonal steps are such routes.
- `encounters γ γ'` is the number `J` of common vertices; `encounterMoment μ κ` is `𝔼 exp(κJ)` for two independent routes with law `μ`, a double sum in `[0, ∞]`; `harmonicR R = ∑_{r=1}^{R} 1/r`.

`BoseHubbard/Defs/Hubbard.lean` (the Bose–Hubbard model):

- `Site L` is `Λ_L = (ℤ/Lℤ)³`; `nbrs x` is the set of sites `x ± e_i` other than `x` (six distinct sites for `L ≥ 3`).
- The repulsion `U ∈ (0, ∞]` is a value of `[0, ∞]`. `Config U L N` is the occupation basis of the `N`-particle bosonic sector: multisets of `N` sites, with only those with every `n_x ≤ 1` for `U = ∞` (the hard core).
- `hop U L N x y` is the matrix of `a_x^† a_y` in this basis (compressed to the hard-core space for `U = ∞`): for `x ≠ y` its entry from `s` to `s′` is `√n_y(s) · √n_x(s′)` when `s′` is `s` with one particle moved from `y` to `x`; `hop U L N x x` is the number operator `n_x`.
- `hamiltonian U L N` is `∑_x ∑_{y ∈ nbrs x} (n_x − a_x^† a_y) + (U/2) ∑_x n_x (n_x − 1)`, which is the paper's sum over unordered bonds `∑ (−a_x^† a_y − a_y^† a_x + n_x + n_y)` written over directed bonds; for `U = ∞` the interaction term is absent.
- `gibbsExpect H A T = Tr(e^{−H/T} A) / Tr e^{−H/T}`; `IsGroundVector H ψ` says that `ψ ≠ 0` minimizes the Rayleigh quotient of `H`; `groundExpect A ψ = ⟨ψ, Aψ⟩/⟨ψ, ψ⟩`.
- `oneBody U L N T x y = γ^{(1)}(x, y) = ⟨a_y^† a_x⟩` and `condensateFraction U L N T = ⟨u_0, γ^{(1)} u_0⟩/N` with `u_0 = L^{−3/2} 1` (real parts are taken; the quantities are real); `groundCondensateFraction` is the same in a ground vector. `tempCeiling ρ = ρ / log(1/ρ)` is `T_*(ρ)`; `freeEnergy U L N T = −T log Tr e^{−H/T}` is `F_N`.

`BoseHubbard/Defs/Spin.lean` (the XY model): spin configurations `Λ_L → Bool`; `sPlus`, `sMinus`, `sZ` are `S^+`, `S^−`, `S^z`; `sX = (S^+ + S^−)/2`, `sY = (S^+ − S^−)/(2i)`; `xyHamiltonian L = −2 ∑_{bonds} (S_x^x S_y^x + S_x^y S_y^y)`; `Sector L N` is the sector `∑_x S_x^z = N − L³/2`; `compress` restricts an operator to it; `xyCorrelation L N T = L^{−6} ∑_{x,y} ⟨S_x^+ S_y^−⟩` in the Gibbs state on the sector, and `xyGroundCorrelation` the same in a ground vector.

`BoseHubbard/Defs/Grid.lean`: the rounded grid of Section 4.2: `gridCount L ρ K = n = ⌊L √ρ / K⌋` cells per coordinate of side `s = L/n`, boundaries `⌊i s⌋`, and `gridCell L n c` the cell with index `c ∈ {0, …, n − 1}³`.

`BoseHubbard/Defs/Claims.lean`: `TheoremAClaim` is Theorem A as printed (for every `U₀ > 0` there are `ρ_* > 0`, `c_* > 0` and, for each `0 < ρ < ρ_*`, a volume `L₀` such that for all `U ∈ [U₀, ∞]`, `L ≥ L₀`, `ρ/2 ≤ N/L³ ≤ 2ρ`, the condensate fraction is at least `c_*` at every `0 < T ≤ T_*(ρ)` and in every ground vector); `TheoremAFiniteClaim` is its case `U < ∞`, `T > 0`. `cellPairAverage` is `(|a| |b|)⁻¹ ∑_{y ∈ a, z ∈ b} γ^{(1)}(y, z)`; `TheoremAPrimeClaim` is Theorem A′ as printed (with `K, c, ρ_* > 0`, every two distinct cells of the grid have average at least `cρ`), and `TheoremAPrimeFiniteClaim` its case `U < ∞`, `T > 0`. None of the four propositions is proved here.

## Proved

Each item names the theorem and what it proves. The complete list of hypotheses of each theorem is its statement in `Paper/Statements.lean`; its row of CLAIM_MAP.tsv summarizes the scope.

- **Remark 2.1 on `ℤ²`** (`remark_2_1`). For every probability law on routes from `a` to `b` whose steps have sup-norm at most one, with `n = ‖a − b‖_∞`, every `κ > 0`, every integer `R ≥ 1` and every integer `0 ≤ k ≤ ⌊n/(2R)⌋`: `𝔼 exp(κJ) ≥ ((e^κ − 1) H_R / 8)^k`.
- **Remark 2.1 on square discrete tori** (`remark_2_1_torus`): the same for every side length `m ≥ 1`, with the torus sup-distance.
- **Exponential lower bound** (`remark_2_1_exponential`, `remark_2_1_exponential_torus`): for every `κ > 0` there is `R ≥ 1` with `𝔼 exp(κJ) ≥ 2^{⌊n/(2R)⌋}` for every such law and all endpoints (on tori, one `R` for all side lengths).
- **Corollary C, the identification** (`corollary_C_identification`). For `U = ∞` and `L ≥ 3`, sending a spin configuration with `N` up spins to its set of up sites identifies the sector with the hard-core basis so that `n_x = S_x^z + 1/2`, `a_x^† a_y = S_x^+ S_y^−` and `H^∞_{N,L} = −2 ∑_{bonds} (S_x^x S_y^x + S_x^y S_y^y) + 6N` on the sector.
- **Corollary C from Theorem A** (`corollary_C_of_theorem_A`). Theorem A implies Corollary C: there are `ρ_*`, `c_* > 0` and volumes `L₀(·)` such that `L^{−6} ∑_{x,y} ⟨S_x^+ S_y^−⟩ ≥ c_* (σ + 1/2)` at every `0 < T ≤ T_*(σ + 1/2)` and in every ground vector of the sector, whenever `0 < N/L³ = σ + 1/2 < ρ_*` and `L ≥ L₀(σ + 1/2)`.
- **Theorem A, hard core and zero temperature** (`theorem_A_hard_core_and_zero_temperature`). The bound of Theorem A for finite `U ∈ [U₀, ∞)` and positive temperatures implies the full Theorem A, at `U = ∞` and in every ground vector at `T = 0`.
- **Theorem A′, hard core and zero temperature** (`theorem_A_prime_hard_core_and_zero_temperature`). The bound of Theorem A′ for finite `U` and positive temperatures implies the full Theorem A′, at `U = ∞` and in every ground vector at `T = 0` (the last sentence of the proof of Theorem A′).
- **From cells to the condensate** (`theorem_A_finite_of_theorem_A_prime_finite`; not printed in the paper). The case `U < ∞`, `T > 0` of Theorem A′ implies the same case of Theorem A. With the two previous items, Theorem A, Theorem A′ and Corollary C all follow from the single premise `TheoremAPrimeFiniteClaim`, which is not proved here.
- **Hard-core connectivity** (`hard_core_configurations_connected`). For `U = ∞` and `N < L³`, any two hard-core configurations are joined by a chain of single nearest-neighbour hops onto empty sites.
- **The last step of Theorem A** (`theorem_A_cauchy_schwarz`). If `ν ≪ μ`, `μ` is finite, `ν` is σ-finite with mass at least `υ/2` and `∫ (dν/dμ)² dμ ≤ C`, then `μ` has mass at least `υ²/(4C)`.
- **The trial-state bound in the proof of Corollary 8.1** (`trial_free_energy_bound`). For `U ∈ (0, ∞]`, `L ≥ 3`, `V = L³`, every `j ≤ V` and every `T > 0`: `F_j ≤ 6j(j − 1)/(V − 1)`.

## Not proved

Theorem A, Theorem A′ and Corollary 8.1, and the lemmas and propositions of Sections 4 and 5 (the local estimates, the Feynman–Kac representation and the lattice second moment), are not proved here. Corollary C is not proved either: its deduction from Theorem A is. [AUDIT_NOTES.md](AUDIT_NOTES.md) records where a Lean proof takes a different route from the printed one.

## How this release was checked

[AUDIT.md](AUDIT.md) lists the axioms that Lean reports for every mapped theorem. `comparator/` holds the statements with their proofs left open and the configuration for `lake comparator`, which checks that the library proves exactly those statements.
